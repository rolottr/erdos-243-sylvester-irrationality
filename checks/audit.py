"""Replay each project module and check the statement and theorem dependencies."""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess


def run(*args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


def check_packages():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    for item in manifest["packages"]:
        directory = Path(manifest["packagesDir"]) / item["name"]
        head = run("git", "-C", directory, "rev-parse", "HEAD", capture_output=True)
        if head.stdout.strip() != item["rev"]:
            raise SystemExit(f"Unexpected revision of {directory}")
        run("git", "-C", directory, "diff", "--quiet", "HEAD", "--")
    print("Dependency revisions match lake-manifest.json")


def check_sources():
    files = [Path("E243.lean"), *sorted(Path("E243").rglob("*.lean"))]
    if len(files) != 16:
        raise SystemExit("Expected 16 Lean files")
    forbidden = re.compile(r"\b(sorry|admit|native_decide|axiom|ofReduceBool|trustCompiler)\b")
    for path in files:
        match = forbidden.search(path.read_text())
        if match:
            raise SystemExit(f"Forbidden token {match[0]} in {path}")
    return [".".join(path.with_suffix("").parts) for path in files]


def statement_check():
    # Keep the original argument list, changing only declaration syntax into a forall.
    header = Path("checks/upstream.txt").read_bytes()
    if sha256(header).hexdigest() != "090bd6450bb06fe9d16cc3f48710add6507e6c4ead109dbfcdaf884d97c42e2e":
        raise SystemExit("Unexpected upstream header")
    args, conclusion = header.decode().removeprefix("theorem erdos_243 ").split(" :\n")
    return f"""import E243
open Filter
open scoped Topology
set_option linter.unusedVariables false in
example : (∀ {args},
{conclusion.rstrip()}) ↔ E243.SeedLock := E243.erdos_243_iff_seed_lock
"""


def check_theorems():
    names = Path("checks/theorems.txt").read_text().splitlines()
    if len(names) != 55 or len(set(names)) != 55:
        raise SystemExit("Expected 55 distinct theorem names")
    if not all(re.fullmatch(r"E243\.[A-Za-z0-9_.]+", name) for name in names):
        raise SystemExit("Malformed theorem list")
    source = statement_check() + "".join(f"#print axioms {name}\n" for name in names)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="")
    proc.check_returncode()
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", proc.stdout, re.M)
    if [name for name, _ in rows] != names:
        raise SystemExit("Missing or unexpected axiom output")
    for name, axioms in rows:
        if set(axioms.split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axioms for {name}")
    print("PASS 55 axiom checks and exact upstream proposition on the left of the equivalence")


if __name__ == "__main__":
    modules = check_sources()
    check_packages()
    run("lake", "env", "leanchecker", *modules)
    print(f"PASS kernel replay of {len(modules)} modules")
    check_theorems()
