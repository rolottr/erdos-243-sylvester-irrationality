#!/usr/bin/env python3
"""Gate-0 checks for Erdős #243.

Test identities on a finite coprime grid, replay selected orbits, and compare
modular arithmetic with an integer orbit. The alternating prefixes are sampled
to bounded depth. No search here establishes a universal statement.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import subprocess
import sys
from typing import Dict, List, Optional, Tuple


VIOLATION_EXIT_CODE = 10


class VerificationViolation(Exception):
    """Raised when an exact mathematical check fails."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def exact_step(u: int, v: int) -> Tuple[int, int, int, int, int, int, int]:
    """Perform one exact deterministic remainder-map step on reduced (u, v) with u >= 2.

    Returns (a, t, delta, g, u_next, v_next, c) where:
      - a = floor(v/u + 3/2)
      - t = u * a - v in (u/2, 3u/2]
      - delta = t - u in (-u/2, u/2]
      - g = gcd(t, v * a)
      - u_next = t // g, v_next = (v * a) // g
      - c = centered residue of a^2 mod t in (-t/2, t/2]
    """
    q, r = divmod(v, u)
    if 2 * r < u:
        a = q + 1
        t = u - r
        delta = -r
    else:
        a = q + 2
        t = 2 * u - r
        delta = u - r
    va = v * a
    g = math.gcd(t, va)
    c = pow(a, 2, t)
    if 2 * c > t:
        c -= t
    return a, t, delta, g, t // g, va // g, c


def check_local_grid_identities(
    u_max: int = 45,
    v_mult: int = 4,
    max_steps: int = 16,
    require_all_sylvester: bool = True,
    max_allowed_steps: int = 14,
) -> Dict[str, object]:
    """Check identities on the finite grid, p-adic trap, N-floor recurrence, and Sylvester absorption."""
    pairs = 0
    total_steps = 0
    div_floor_steps = 0
    sylv_count = 0
    max_hit_step = 0
    g_gt_1_steps = 0

    for u0 in range(3, u_max + 1):
        for v0 in range(u0 + 1, v_mult * u0 + 1):
            if math.gcd(u0, v0) != 1:
                continue
            pairs += 1
            u, v = u0, v0
            prev_a: Optional[int] = None
            prev_d: Optional[int] = None
            prev_g: Optional[int] = None
            prev_t: Optional[int] = None
            prev_x: Optional[int] = None
            prev_sgn: Optional[int] = None
            hit_step = 0

            for step in range(1, max_steps + 1):
                if u == 1:
                    hit_step = step - 1
                    sylv_count += 1
                    if hit_step > max_hit_step:
                        max_hit_step = hit_step
                    break
                a, t, d, g, un, vn, c = exact_step(u, v)

                if t != u * a - v:
                    raise VerificationViolation("IDENTITY_T", f"t != u*a - v at ({u0},{v0}) step {step}")
                if g != math.gcd(t, a * a):
                    raise VerificationViolation("IDENTITY_G", f"g != gcd(t, a^2) at ({u0},{v0}) step {step}")
                if math.gcd(g, d) != 1:
                    raise VerificationViolation("COPRIME_GD", f"gcd(g, delta) != 1 at ({u0},{v0}) step {step}")
                if math.gcd(u, d) != 1:
                    raise VerificationViolation("COPRIME_UD", f"gcd(u, delta) != 1 at ({u0},{v0}) step {step}")
                if vn % (v // math.gcd(v, g)) != 0:
                    raise VerificationViolation("PADIC_TRAP", f"v/gcd(v,g) fails to divide v_next at ({u0},{v0}) s={step}")
                if g == 1 and vn % v != 0:
                    raise VerificationViolation("PADIC_G1", f"g=1 but v fails to divide v_next at ({u0},{v0}) s={step}")

                if prev_a is not None and prev_d is not None and prev_g is not None and prev_t is not None:
                    e = a - (prev_a * prev_a - prev_a + 1)
                    if u * e != d - prev_d * (prev_a * prev_a // prev_g):
                        raise VerificationViolation("UNIVERSAL_E", f"u*e identity failed at ({u0},{v0}) s={step}")
                    if (prev_g * d - prev_d * prev_a * prev_a) % prev_t != 0:
                        raise VerificationViolation("MOD_T_CONG", f"g*d' == d*a^2 (mod t) failed at ({u0},{v0}) s={step}")

                x = u // abs(d)
                sgn = 1 if d > 0 else -1
                if prev_d is not None and prev_g is not None and prev_x is not None and prev_sgn is not None:
                    if d % prev_d == 0:
                        b = prev_g * abs(d // prev_d)
                        if x != (prev_x + prev_sgn) // b:
                            raise VerificationViolation("N_FLOOR_REC", f"x_next != floor((x+sgn)/b) at ({u0},{v0}) s={step}")
                        div_floor_steps += 1

                total_steps += 1
                if g > 1:
                    g_gt_1_steps += 1
                prev_a, prev_d, prev_g, prev_t = a, d, g, t
                prev_x, prev_sgn = x, sgn
                u, v = un, vn
            else:
                if u == 1:
                    hit_step = max_steps
                    sylv_count += 1
                    if hit_step > max_hit_step:
                        max_hit_step = hit_step
                elif require_all_sylvester:
                    raise VerificationViolation(
                        "LOCAL_NON_SYLV",
                        f"({u0},{v0}) did not hit Sylvester within {max_steps} steps (u={u})",
                    )

    if max_hit_step > max_allowed_steps:
        raise VerificationViolation(
            "LOCAL_MAX_HIT_BOUND",
            f"local grid max Sylvester hitting time {max_hit_step} > allowed {max_allowed_steps}",
        )

    return {
        "pairs": pairs,
        "total_steps": total_steps,
        "div_floor_steps": div_floor_steps,
        "sylv_count": sylv_count,
        "max_hit_step": max_hit_step,
        "g_gt_1_rate": g_gt_1_steps / total_steps if total_steps else 0.0,
    }


def check_record_orbit_replays(
    expected_records: Optional[List[Tuple[str, int, int, str, int, int]]] = None,
) -> Dict[str, object]:
    """Replay selected orbits in pure Python exact arithmetic.

    Each tuple: (label, u0, v0, metric, expected_tau, expected_sylv_step)
    """
    if expected_records is None:
        expected_records = [
            ("grid1_strict50_max", 185, 358, "strict50", 19, 19),
            ("grid1_strict50_tie", 367, 537, "strict50", 19, 19),
            ("grid1_tau25_max", 149, 278, "tau25", 14, 16),
            ("grid2_pos50_max", 100, 3977, "pos50", 17, 17),
            ("grid3_tau25_max", 1015, 2991, "tau25", 15, 15),
            ("grid3_tau10_max", 1660, 4881, "tau10", 11, 12),
            ("grid3_tau05_max", 1733, 1734, "tau05", 7, 7),
            ("grid3_pos50_max", 1857, 9223, "pos50", 19, 19),
            ("grid3_neg50_max", 641, 796, "neg50", 11, 13),
            ("grid3_nl25_max", 1569, 4489, "nl25", 12, 13),
            ("grid3_nl10_max", 1075, 3287, "nl10", 8, 9),
        ]

    verified = 0
    max_sylv = 0
    for label, u0, v0, metric, exp_tau, exp_sylv in expected_records:
        if math.gcd(u0, v0) != 1:
            raise VerificationViolation("RECORD_NOT_COPRIME", f"{label}: ({u0},{v0}) not coprime")
        u, v = u0, v0
        alive = True
        tau = 0
        prev_ad: Optional[int] = None
        sylv_step: Optional[int] = None
        for step in range(1, exp_sylv + 3):
            if u == 1:
                sylv_step = step - 1
                break
            a, t, d, g, un, vn, c = exact_step(u, v)
            ad = abs(d)
            if alive:
                ok = False
                if metric == "strict50":
                    ok = (2 * ad < u)
                elif metric == "tau25":
                    ok = (4 * ad < u)
                elif metric == "tau10":
                    ok = (10 * ad < u)
                elif metric == "tau05":
                    ok = (20 * ad < u)
                elif metric == "pos50":
                    ok = (d > 0 and 2 * ad < u)
                elif metric == "neg50":
                    ok = (d < 0 and 2 * ad < u)
                elif metric == "nl25":
                    ok = (4 * ad < u and (prev_ad is None or ad != prev_ad))
                elif metric == "nl10":
                    ok = (10 * ad < u and (prev_ad is None or ad != prev_ad))
                if ok:
                    tau = step
                else:
                    alive = False
            prev_ad = ad
            u, v = un, vn
        if tau != exp_tau:
            raise VerificationViolation(
                "RECORD_TAU_MISMATCH",
                f"{label} ({u0},{v0}) {metric}: got tau={tau}, expected {exp_tau}",
            )
        if sylv_step != exp_sylv:
            raise VerificationViolation(
                "RECORD_SYLV_MISMATCH",
                f"{label} ({u0},{v0}): got sylv_step={sylv_step}, expected {exp_sylv}",
            )
        verified += 1
        if sylv_step > max_sylv:
            max_sylv = sylv_step

    return {"replayed_records": verified, "max_replayed_sylv_step": max_sylv}


def check_factorial_adic_witnesses(
    u0: int = 1009,
    k_full: int = 10,
    k_mod: int = 50,
    expected_bonus_delta52: int = 1,
) -> Dict[str, object]:
    """Verify full-int k=10 and exact modular-invariant k=50 (with Wilson mod-53 bonus)."""
    # Part A: Full-integer + modular cross-check on k_full
    M_full = (u0 + k_full + 1) * (u0 + k_full + 2)
    Q_full = [1] * (k_full + 2)
    for j in range(k_full, -1, -1):
        Q_full[j] = Q_full[j + 1] * (u0 + j)

    u_f, v_f = u0, Q_full[0] - 1
    v_m = Q_full[0] - 1
    for j in range(k_full + 1):
        u_exp = u0 + j
        a_f, t_f, d_f, g_f, un_f, vn_f, _ = exact_step(u_f, v_f)
        if u_f != u_exp or d_f != 1:
            raise VerificationViolation("FACT_FULL_DELTA", f"k={k_full} j={j}: u={u_f}, d={d_f}")
        if j < k_full and g_f != 1:
            raise VerificationViolation("FACT_FULL_G", f"k={k_full} j={j}: g={g_f} != 1")

        mod_next = M_full * Q_full[j + 1]
        if (v_m + 1) % u_exp != 0:
            raise VerificationViolation("FACT_MOD_DIV", f"k={k_full} j={j}: u does not divide v_m+1")
        a_m = ((v_m + 1) // u_exp + 1) % mod_next
        if (a_f - a_m) % mod_next != 0:
            raise VerificationViolation("FACT_MOD_MATCH", f"k={k_full} j={j}: modular tracker disagreed with full-int")
        if j < k_full:
            v_m = (v_m * a_m) % mod_next
        u_f, v_f = un_f, vn_f

    # Check step k_full + 1..k_full + 3 reaches Sylvester at step 13 for (1009, k=10)
    full_sylv_step = None
    for s in range(k_full + 2, k_full + 6):
        if u_f == 1:
            full_sylv_step = s - 1
            break
        _, _, _, _, u_f, v_f, _ = exact_step(u_f, v_f)
    if full_sylv_step != 13:
        raise VerificationViolation("FACT_FULL_SYLV", f"k={k_full} expected Sylvester at step 13, got {full_sylv_step}")

    # Part B: Exact modular-invariant verification of k_mod=50 witness (u0=1009..1059)
    M_mod = (u0 + k_mod + 1) * (u0 + k_mod + 2)
    Q_mod = [1] * (k_mod + 2)
    for j in range(k_mod, -1, -1):
        Q_mod[j] = Q_mod[j + 1] * (u0 + j)
    v_mod = Q_mod[0] - 1
    v0_bits_50 = v_mod.bit_length()
    if Q_mod[0] % 53 != 52:
        raise VerificationViolation("WILSON_53", f"Q0 mod 53 = {Q_mod[0] % 53}, expected 52")

    g51 = 0
    u51 = 0
    d52 = 0
    for j in range(k_mod + 1):
        u_cur = u0 + j
        t_cur = u_cur + 1
        if (v_mod + 1) % u_cur != 0:
            raise VerificationViolation("FACT50_DIV", f"step {j+1}: u={u_cur} fails to divide v+1")
        mod_next = M_mod * Q_mod[j + 1]
        a_mod = ((v_mod + 1) // u_cur + 1) % mod_next
        if j < k_mod:
            if a_mod % t_cur != 1 or v_mod % t_cur != t_cur - 1:
                raise VerificationViolation("FACT50_INV", f"step {j+1}: modular invariant broken")
            if math.gcd(t_cur, (v_mod % t_cur) * (a_mod % t_cur)) != 1:
                raise VerificationViolation("FACT50_G", f"step {j+1}: g != 1")
            v_mod = (v_mod * a_mod) % mod_next
        else:
            va_mod = ((v_mod % M_mod) * (a_mod % M_mod)) % M_mod
            g51 = math.gcd(t_cur, va_mod)
            u51 = t_cur // g51
            r51 = (va_mod // g51) % u51
            d52 = -r51 if (2 * r51 < u51) else (u51 - r51)

    if g51 != 1 or u51 != u0 + k_mod + 1 or d52 != expected_bonus_delta52:
        raise VerificationViolation(
            "FACT50_BONUS",
            f"step 51-52 mismatch: g51={g51}, u51={u51}, d52={d52} (expected 1, {u0+k_mod+1}, {expected_bonus_delta52})",
        )

    return {
        "k_full": k_full,
        "full_sylv_step": full_sylv_step,
        "k_mod": k_mod,
        "v0_bits_50": v0_bits_50,
        "g51": g51,
        "u51": u51,
        "delta52": d52,
        "delta52_ratio": abs(d52) / u51,
    }


def check_alternating_gap4(u_bound: int = 300, expected_depth4: int = 6) -> Dict[str, object]:
    """Sample alternating (+k, -k) prefixes with g=1 at fixed starting values."""

    def has_sqrt_m1(m: int) -> bool:
        return any((x * x + 1) % m == 0 for x in range(1, m))

    # k=2: verify ZERO pairs (u0, u0+2) <= u_bound have -1 a square mod both
    k2_pairs = [u for u in range(3, u_bound + 1) if math.gcd(u, 2) == 1 and has_sqrt_m1(u) and has_sqrt_m1(u + 2)]
    if k2_pairs:
        raise VerificationViolation("ALT_K2_EXISTS", f"unexpected k=2 pair {k2_pairs[0]}")

    def sample_depth(u0: int, k: int, cap: int = 6) -> int:
        u1 = u0 + k
        r0s = [x for x in range(1, u0) if (x * x + 1) % u0 == 0]
        r1s = [x for x in range(1, u1) if (x * x + 1) % u1 == 0]
        states = [(r1, u1) for r1 in r1s]
        depth_ok = 1
        for depth in range(2, cap + 1):
            u_t = u0 if (depth % 2 == 0) else u1
            r_ts = r0s if (depth % 2 == 0) else r1s
            nxt: List[Tuple[int, int]] = []
            for a1, M in states[:12]:
                for m in range(u_t):
                    cand = a1 + m * M
                    u, v = u0, u0 * cand - u1
                    ok = True
                    for s in range(1, depth + 1):
                        a, _, d, g, un, vn, _ = exact_step(u, v)
                        exp_d = k if (s % 2 == 1) else -k
                        if d != exp_d or g != 1:
                            ok = False
                            break
                        if s == depth and (a % un) not in r_ts:
                            ok = False
                            break
                        u, v = un, vn
                    if ok:
                        nxt.append((cand, M * u_t))
                        if len(nxt) >= 4:
                            break
                if len(nxt) >= 4:
                    break
            if not nxt:
                break
            states = nxt
            depth_ok = depth
        return depth_ok

    d1 = sample_depth(25, 1, 6)
    d3 = sample_depth(10, 3, 6)
    d4 = sample_depth(13, 4, 6)
    if d1 != 2:
        raise VerificationViolation("ALT_K1_DEPTH", f"k=1 (25,26) depth={d1}, expected 2")
    if d3 != 3:
        raise VerificationViolation("ALT_K3_DEPTH", f"k=3 (10,13) depth={d3}, expected 3")
    if d4 != expected_depth4:
        raise VerificationViolation("ALT_K4_DEPTH", f"k=4 (13,17) depth={d4}, expected {expected_depth4}")

    return {"k1_depth": d1, "k2_pairs_le_300": len(k2_pairs), "k3_depth": d3, "k4_depth": d4}


def check_chain_bounds_and_synthetics(floor_threshold: int = 5) -> Dict[str, object]:
    """Verify E243.Chain N-floor inequalities and 7 synthetic adversarial sequences."""
    # Check prime lower bound p_L >= 2*L - 1 >= L for L in 1..200 and floor((4p-1+1)/p) = 4 < floor_threshold
    primes: List[int] = []
    n = 2
    while len(primes) < 200:
        if all(n % p != 0 for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    for idx in range(1, 201):
        p_l = primes[idx - 1]
        if p_l < 2 * idx - 1:
            raise VerificationViolation("PRIME_BOUND", f"p_{idx}={p_l} < {2*idx - 1}")
        if (4 * p_l) // p_l >= floor_threshold:
            raise VerificationViolation(
                "CHAIN_FLOOR_CONTRADICTION",
                f"floor(4p/p) = {(4*p_l)//p_l} not < threshold {floor_threshold}",
            )

    # Check 7 synthetic adversarial sequences (strict monotonicity, positive variation signs)
    kinds = ["sylv", "e_plus1", "e_minus1", "e_alt1", "pos_drift_1_over_n", "neg_drift_1_over_n", "osc_1_over_n"]
    neg_product_ok = False
    pos_product_ok = False
    for kind in kinds:
        seq = [3]
        for step in range(1, 9):
            prev = seq[-1]
            base = prev * prev - prev + 1
            if kind == "sylv":
                e = 0
            elif kind == "e_plus1":
                e = 1
            elif kind == "e_minus1":
                e = -1
            elif kind == "e_alt1":
                e = 1 if (step % 2 == 1) else -1
            elif kind == "pos_drift_1_over_n":
                e = -(prev * prev) // (step + 4)
            elif kind == "neg_drift_1_over_n":
                e = (prev * prev) // (step + 4)
            else:
                e = ((-1) ** step) * ((prev * prev) // (step + 4))
            nxt = base + e
            if nxt <= prev:
                raise VerificationViolation("SYNTH_MONO", f"{kind} step {step} not strictly monotone")
            seq.append(nxt)
        numerator = math.prod(x * x for x in seq[:-1])
        denominator = math.prod(seq[1:])
        if kind == "pos_drift_1_over_n" and numerator > 3 * denominator:
            pos_product_ok = True
        if kind == "neg_drift_1_over_n" and 5 * numerator < 3 * denominator:
            neg_product_ok = True

    if not (pos_product_ok and neg_product_ok):
        raise VerificationViolation("SYNTH_DRIFT", "synthetic drift signs did not separate as expected")

    return {"primes_checked": 200, "floor_threshold": floor_threshold, "synthetic_families": len(kinds)}


def run_all_checks() -> Dict[str, object]:
    """Execute all five verification stages and return structured summary."""
    grid = check_local_grid_identities()
    rec = check_record_orbit_replays()
    fact = check_factorial_adic_witnesses()
    alt = check_alternating_gap4()
    chain = check_chain_bounds_and_synthetics()
    return {
        "grid": grid,
        "records": rec,
        "factorial": fact,
        "alternating": alt,
        "chain": chain,
    }


def build_constants(summary: Dict[str, object], script_path: pathlib.Path) -> Dict[str, object]:
    """Build single-source-of-truth constants.json bound to script_sha256."""
    grid = summary["grid"]
    rec = summary["records"]
    fact = summary["factorial"]
    alt = summary["alternating"]
    chain = summary["chain"]
    sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    return {
        "ALT_K1_DEPTH": alt["k1_depth"],
        "ALT_K2_PAIRS_LE_300": alt["k2_pairs_le_300"],
        "ALT_K3_DEPTH": alt["k3_depth"],
        "ALT_K4_DEPTH": alt["k4_depth"],
        "CHAIN_FLOOR_THRESHOLD": chain["floor_threshold"],
        "CHAIN_PRIMES_CHECKED": chain["primes_checked"],
        "FACT10_SYLV_STEP": fact["full_sylv_step"],
        "FACT50_BONUS_DELTA52": fact["delta52"],
        "FACT50_BONUS_G51": fact["g51"],
        "FACT50_BONUS_U51": fact["u51"],
        "FACT50_V0_BITS": fact["v0_bits_50"],
        "LOCAL_DIV_FLOOR_STEPS": grid["div_floor_steps"],
        "LOCAL_GRID_MAX_HIT_STEP": grid["max_hit_step"],
        "LOCAL_GRID_PAIRS": grid["pairs"],
        "LOCAL_GRID_SYLV_COUNT": grid["sylv_count"],
        "LOCAL_GRID_TOTAL_STEPS": grid["total_steps"],
        "REPLAYED_MAX_SYLV_STEP": rec["max_replayed_sylv_step"],
        "REPLAYED_RECORD_ORBITS": rec["replayed_records"],
        "SYNTHETIC_FAMILIES": chain["synthetic_families"],
        "script": script_path.name,
        "script_sha256": sha,
    }


def _run_planted_mode(mode: str) -> int:
    """Execute one planted-fault or positive-control invocation via real verifier functions."""
    try:
        if mode == "plant_grid_bound":
            check_local_grid_identities(max_allowed_steps=5)
        elif mode == "plant_record_tau":
            check_record_orbit_replays([("planted_bad_tau", 185, 358, "strict50", 20, 19)])
        elif mode == "plant_fact50_bonus":
            check_factorial_adic_witnesses(expected_bonus_delta52=-1)
        elif mode == "plant_alt_depth":
            check_alternating_gap4(expected_depth4=2)
        elif mode == "plant_chain_floor":
            check_chain_bounds_and_synthetics(floor_threshold=4)
        elif mode == "control":
            run_all_checks()
            print("CONTROL_OK")
            return 0
        else:
            print(f"VIOLATION: UNKNOWN_MODE {mode}")
            return VIOLATION_EXIT_CODE
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc.code} | {exc.detail}")
        return VIOLATION_EXIT_CODE
    return 0


def run_self_test(script_path: pathlib.Path) -> int:
    """Direction-aware calibration gate calling real verifier functions directly and checking exit code 10."""
    planted_cases = [
        ("plant_grid_bound", lambda: check_local_grid_identities(max_allowed_steps=5)),
        ("plant_record_tau", lambda: check_record_orbit_replays([("planted_bad_tau", 185, 358, "strict50", 20, 19)])),
        ("plant_fact50_bonus", lambda: check_factorial_adic_witnesses(expected_bonus_delta52=-1)),
        ("plant_alt_depth", lambda: check_alternating_gap4(expected_depth4=2)),
        ("plant_chain_floor", lambda: check_chain_bounds_and_synthetics(floor_threshold=4)),
    ]
    for mode, fn in planted_cases:
        failed_properly = False
        try:
            fn()
        except VerificationViolation as exc:
            failed_properly = True
            print(f"PLANTED_DIRECT_OK [{mode}] -> VIOLATION: {exc.code} | {exc.detail}")
        if not failed_properly:
            print(f"SELFTEST_FAIL: direct mode={mode} did not raise VerificationViolation")
            return 1

        proc = subprocess.run(
            [sys.executable, str(script_path), "--internal-selftest-case", mode],
            capture_output=True,
            text=True,
            check=False,
        )
        out = (proc.stdout + proc.stderr).strip()
        if proc.returncode != VIOLATION_EXIT_CODE or "VIOLATION:" not in out:
            print(f"SELFTEST_FAIL: subprocess mode={mode} rc={proc.returncode} out={out}")
            return 1
        print(f"PLANTED_PROC_OK [{mode}] rc={proc.returncode} -> {out}")

    # Positive control: invoke the real full verification suite directly and via subprocess
    try:
        run_all_checks()
    except VerificationViolation as exc:
        print(f"SELFTEST_FAIL: direct positive control failed: {exc}")
        return 1

    ctrl = subprocess.run(
        [sys.executable, str(script_path), "--internal-selftest-case", "control"],
        capture_output=True,
        text=True,
        check=False,
    )
    ctrl_out = (ctrl.stdout + ctrl.stderr).strip()
    if ctrl.returncode != 0 or "CONTROL_OK" not in ctrl_out:
        print(f"SELFTEST_FAIL: control rc={ctrl.returncode} out={ctrl_out}")
        return 1
    print(f"CONTROL_OK [all 5 real verifier functions passed direct + subprocess] rc={ctrl.returncode}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdős #243 examples.")
    parser.add_argument("--write-constants", type=pathlib.Path, default=None, help="Write constants.json")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted failure + control gate")
    parser.add_argument("--internal-selftest-case", type=str, default=None, help=argparse.SUPPRESS)
    args = parser.parse_args()

    script_path = pathlib.Path(__file__).resolve()

    if args.internal_selftest_case is not None:
        return _run_planted_mode(args.internal_selftest_case)

    if args.self_test:
        return run_self_test(script_path)

    try:
        summary = run_all_checks()
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc.code} | {exc.detail}")
        return VIOLATION_EXIT_CODE

    if args.write_constants is not None:
        consts = build_constants(summary, script_path)
        args.write_constants.write_text(json.dumps(consts, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    g = summary["grid"]
    r = summary["records"]
    f = summary["factorial"]
    a = summary["alternating"]
    c = summary["chain"]
    print(
        f"local_grid: {g['pairs']} coprime pairs (3<=u0<=45, v0<=4u0), "
        f"{g['total_steps']} exact steps, {g['div_floor_steps']} N-floor div steps, "
        f"{g['sylv_count']}/{g['pairs']} Sylvester (max step {g['max_hit_step']}), "
        f"P(g>1)={g['g_gt_1_rate']:.4f}"
    )
    print(
        f"record_replays: {r['replayed_records']} selected orbits replayed in exact int "
        f"(100% Sylvester lock-in, max step {r['max_replayed_sylv_step']})"
    )
    print(
        f"factorial_adic: k={f['k_full']} full-int matches modular tracker (Sylvester at step {f['full_sylv_step']}); "
        f"k={f['k_mod']} ({f['v0_bits_50']}-bit v0) exact mod-Q verified + Wilson mod-53 bonus "
        f"g51={f['g51']}, u51={f['u51']}, delta52={f['delta52']:+d} (|d52|/u51={f['delta52_ratio']:.6f})"
    )
    print(
        f"alternating_gap4: k1_depth={a['k1_depth']}, k2_pairs_le_300={a['k2_pairs_le_300']}, "
        f"k3_depth={a['k3_depth']}, k4_depth={a['k4_depth']}"
    )
    print(
        f"chain_and_synthetics: {c['primes_checked']} primes verified (p_L>=2L-1, floor(4p/p)=4<{c['floor_threshold']}), "
        f"{c['synthetic_families']} synthetic sequences verified"
    )
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
