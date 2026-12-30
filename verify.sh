#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

sha256sum --strict -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

for suite in orbit examples; do
  cp "checks/$suite/verify.py" "$tmp/verify.py"
  python3 "$tmp/verify.py" --self-test
  if [[ $suite == orbit ]]; then
    python3 "$tmp/verify.py" --constants
  else
    python3 "$tmp/verify.py" --write-constants "$tmp/constants.json"
  fi
  cmp "$tmp/constants.json" "checks/$suite/constants.json"
  rm "$tmp/constants.json"
done
echo 'PASS Gate-0 controls and finite checks'

lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake build E243
python3 -u checks/audit.py
sha256sum --strict --quiet -c SHA256SUMS
echo 'PASS verification'
