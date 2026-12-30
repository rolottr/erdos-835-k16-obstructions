#!/usr/bin/env python3
"""Standalone Gate-0 exact verifier for Erdős Problem #835 Delsarte and divisibility checks.

Verifies with exact integer and rational arithmetic:
1. Explicit k=2 witness for Property 2 (proper 3-coloring of J(4, 2)).
2. Exact Delsarte LP strong duality on J(2k, k) for all 2 <= k <= 30:
   - Even k >= 2: LP_Delsarte(J(2k, k)) = C_k = C(2k, k) / (k + 1)
     via Hoffman PSD matrix M_even = k*I + A_1 >= 0 and primal inner distribution a_d.
   - Odd k >= 3: LP_Delsarte(J(2k, k)) = C(2k, k) / (k + 2)
     via PSD matrix M_odd = (k - 1)*I + A_1 - A_k >= 0 and exact primal distribution a_d.
   Cross-checked against an independent exact rational simplex solver on 2 <= k <= 8.
3. Steiner divisibility sieve (all lambda_r in Z iff k + 1 is prime) for 2 <= k <= 30,

4. Quotient self-loop obstruction for cyclic shifts of length >= k + 1 on J(2k, k),
   and k = 16 automorphism refinement (eliminating Z_21 and checking F_21 / Z_17 quotients assuming free actions).
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

VIOLATION_EXIT = 10


def fail_violation(msg: str) -> None:
    print(f"VIOLATION: {msg}")
    raise SystemExit(VIOLATION_EXIT)


def eberlein(n: int, k: int, d: int, j: int) -> int:
    return sum(
        ((-1) ** r) * comb(j, r) * comb(k - j, d - r) * comb(n - k - j, d - r)
        for r in range(d + 1)
    )


def dual_Q(n: int, k: int, j: int, d: int) -> Fraction:
    mj = comb(n, j) - (comb(n, j - 1) if j > 0 else 0)
    vd = comb(k, d) * comb(n - k, d)
    return Fraction(mj * eberlein(n, k, d, j), vd)


def verify_k2_witness(coloring: dict[tuple[int, int], int]) -> int:
    """Verify Property 2 on a 3-coloring of 2-subsets of {0,1,2,3}."""
    k = 2
    n = 4
    subsets = list(itertools.combinations(range(n), k))
    if len(coloring) != len(subsets):
        print(f"VIOLATION: k=2 witness domain size {len(coloring)} != {len(subsets)}")
        raise SystemExit(VIOLATION_EXIT)
    for s in subsets:
        if s not in coloring or coloring[s] not in (0, 1, 2):
            print(f"VIOLATION: k=2 witness missing or invalid color on {s}")
            raise SystemExit(VIOLATION_EXIT)
    checked_triples = 0
    for triple in itertools.combinations(range(n), k + 1):
        seen = {coloring[triple[:i] + triple[i + 1 :]] for i in range(k + 1)}
        if seen != {0, 1, 2}:
            print(f"VIOLATION: k=2 witness triple {triple} saw colors {sorted(seen)} != [0, 1, 2]")
            raise SystemExit(VIOLATION_EXIT)
        checked_triples += 1
    return checked_triples


def verify_delsarte_strong_duality(k_max: int, even_bound_shift: Fraction = Fraction(0)) -> dict[str, object]:
    """Verify exact closed-form primal + dual Delsarte LP certificates for 2 <= k <= k_max."""
    if k_max < 2:
        print(f"VIOLATION: k_max={k_max} < 2")
        raise SystemExit(VIOLATION_EXIT)
    min_even_gap = None
    min_odd_gap = None
    checked_count = 0
    for k in range(2, k_max + 1):
        n = 2 * k
        total_v = comb(n, k)
        if k % 2 == 0:
            a = [
                Fraction(comb(k, d) ** 2 + k * eberlein(n, k, d, k), k + 1)
                for d in range(k + 1)
            ]
            if a[0] != 1 or a[1] != 0 or any(val < 0 for val in a):
                print(f"VIOLATION: even k={k}: primal distribution invalid")
                raise SystemExit(VIOLATION_EXIT)
            for j in range(1, k + 1):
                q_val = sum(a[d] * dual_Q(n, k, j, d) for d in range(k + 1))
                if q_val < 0:
                    print(f"VIOLATION: even k={k}, j={j}: MacWilliams Q_j={q_val} < 0")
                    raise SystemExit(VIOLATION_EXIT)
            primal_val = sum(a)
            for j in range(k + 1):
                mu_j = k + eberlein(n, k, 1, j)
                if mu_j < 0:
                    print(f"VIOLATION: even k={k}, j={j}: M_even eigenvalue {mu_j} < 0")
                    raise SystemExit(VIOLATION_EXIT)
            dual_val = Fraction(total_v * k, k + eberlein(n, k, 1, 0)) - even_bound_shift
            if primal_val != Fraction(total_v, k + 1):
                fail_violation(f"even k={k}: incorrect primal objective")
            if primal_val > dual_val:
                print(
                    f"VIOLATION: even k={k}: weak duality violated (primal={primal_val} > dual={dual_val})"
                )
                raise SystemExit(VIOLATION_EXIT)
            if primal_val != dual_val:
                print(
                    f"VIOLATION: even k={k}: strong duality gap (primal={primal_val} != dual={dual_val})"
                )
                raise SystemExit(VIOLATION_EXIT)
            gap = Fraction(total_v, k + 1) - dual_val
            min_even_gap = gap if min_even_gap is None else min(min_even_gap, gap)
        else:
            a = [
                Fraction(
                    comb(k, d) ** 2
                    + Fraction(k, 2) * eberlein(n, k, d, k - 1)
                    + Fraction(k + 2, 2) * eberlein(n, k, d, k),
                    k + 2,
                )
                for d in range(k + 1)
            ]
            if a[0] != 1 or a[1] != 0 or a[k] != 0 or any(val < 0 for val in a):
                print(f"VIOLATION: odd k={k}: primal distribution invalid")
                raise SystemExit(VIOLATION_EXIT)
            for j in range(1, k + 1):
                q_val = sum(a[d] * dual_Q(n, k, j, d) for d in range(k + 1))
                if q_val < 0:
                    print(f"VIOLATION: odd k={k}, j={j}: MacWilliams Q_j={q_val} < 0")
                    raise SystemExit(VIOLATION_EXIT)
            primal_val = sum(a)
            for j in range(k + 1):
                mu_j = (k - 1) + eberlein(n, k, 1, j) - eberlein(n, k, k, j)
                if mu_j < 0:
                    print(f"VIOLATION: odd k={k}, j={j}: M_odd eigenvalue {mu_j} < 0")
                    raise SystemExit(VIOLATION_EXIT)
            mu_0 = (k - 1) + eberlein(n, k, 1, 0) - eberlein(n, k, k, 0)
            dual_val = Fraction(total_v * (k - 1), mu_0)
            if primal_val != dual_val:
                print(
                    f"VIOLATION: odd k={k}: strong duality gap (primal={primal_val} != dual={dual_val})"
                )
                raise SystemExit(VIOLATION_EXIT)
            target_odd = Fraction(total_v, k + 2)
            if dual_val != target_odd:
                print(f"VIOLATION: odd k={k}: dual_val={dual_val} != C(2k,k)/(k+2)={target_odd}")
                raise SystemExit(VIOLATION_EXIT)
            gap = Fraction(total_v, k + 1) - dual_val
            min_odd_gap = gap if min_odd_gap is None else min(min_odd_gap, gap)
        checked_count += 1
    return {
        "checked_count": checked_count,
        "min_even_gap": min_even_gap,
        "min_odd_gap": min_odd_gap,
    }


def solve_delsarte_simplex_exact(n: int, k: int) -> Fraction:
    """Independent exact rational simplex solver for Delsarte LP on J(n, k), d_min=2."""
    ds = list(range(2, k + 1))
    m = k
    nv = len(ds)
    tab: list[list[Fraction]] = []
    for j in range(1, k + 1):
        row = (
            [-dual_Q(n, k, j, d) for d in ds]
            + [Fraction(1 if i == j - 1 else 0) for i in range(m)]
            + [dual_Q(n, k, j, 0)]
        )
        tab.append(row)
    tab.append([Fraction(-1) for _ in ds] + [Fraction(0) for _ in range(m + 1)])
    basis = list(range(nv, nv + m))
    ncols = nv + m
    while True:
        ent = next((c for c in range(ncols) if tab[m][c] < 0), None)
        if ent is None:
            break
        leave = None
        best_ratio = None
        for r in range(m):
            if tab[r][ent] > 0:
                ratio = tab[r][-1] / tab[r][ent]
                if best_ratio is None or ratio < best_ratio or (
                    ratio == best_ratio and basis[r] < basis[leave]
                ):
                    best_ratio = ratio
                    leave = r
        if leave is None:
            fail_violation(f"Simplex unbounded at J({n},{k})")
        piv = tab[leave][ent]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][ent] != 0:
                fac = tab[r][ent]
                tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(ncols + 1)]
        basis[leave] = ent
    return Fraction(1) + tab[m][-1]


def verify_simplex_crosscheck(k_simplex_max: int) -> int:
    for k in range(2, k_simplex_max + 1):
        opt = solve_delsarte_simplex_exact(2 * k, k)
        expected = Fraction(comb(2 * k, k), k + 1 if k % 2 == 0 else k + 2)
        if opt != expected:
            print(f"VIOLATION: Simplex mismatch at k={k}: got {opt}, expected {expected}")
            raise SystemExit(VIOLATION_EXIT)
    return k_simplex_max - 1


def is_prime(m: int) -> bool:
    if m < 2:
        return False
    d = 2
    while d * d <= m:
        if m % d == 0:
            return False
        d += 1
    return True


def verify_steiner_divisibility_sieve(k_max: int) -> list[int]:
    """Verify lambda_r in Z for all 0 <= r < k iff k + 1 is prime, for 2 <= k <= k_max."""
    prime_ks = []
    for k in range(2, k_max + 1):
        all_int = all(
            Fraction(comb(2 * k - r, k - 1 - r), k - r).denominator == 1
            for r in range(k)
        )
        if all_int != is_prime(k + 1):
            fail_violation(
                f"Divisibility equivalence failed at k={k}: all_int={all_int}, prime={is_prime(k+1)}"
            )
        if all_int:
            prime_ks.append(k)
    return prime_ks


def verify_quotient_self_loops(k_max: int) -> int:
    """Verify every cyclic shift of length L in [k+1, 2k] creates a J(2k,k) self-loop on {0..k-1}."""
    checked = 0
    for k in range(2, k_max + 1):
        arc = set(range(k))
        for length in range(k + 1, 2 * k + 1):
            shifted = {(x + 1) % length for x in arc}
            inter = len(arc & shifted)
            if inter != k - 1:
                fail_violation(
                    f"Self-loop check failed at k={k}, L={length}: |S cap g(S)|={inter} != {k-1}"
                )
            checked += 1
    return checked


def verify_k16_automorphism_refinement() -> dict[str, int]:
    """Verify Z_21 impossibility and F_21 / Z_17 quotients assuming free actions at k=16 (p=17)."""
    # At k=16, g_7 has four 7-cycles and 4 fixed points (32 = 4*7 + 4).
    # Any commuting order-3 element g_3 acts on the 4 seven-cycles by a permutation of order | 3,
    # so the number of fixed seven-cycles is in {1, 4}. Each fixed seven-cycle is fixed pointwise
    # because gcd(3, 7) = 1. On the 4 fixed points of g_7, g_3 has fixed-point count in {1, 4}.
    # Thus any commuting g_3 has fixed-point count in {7*c + f : c in {1, 4}, f in {1, 4}} = {8, 11, 29, 32},
    # none of which equals the uniquely allowed value f(g_3) = 2!
    possible_f_g3 = sorted({7 * c + f for c in (1, 4) for f in (1, 4)})
    if 2 in possible_f_g3:
        fail_violation(f"Z_21 elimination failed: 2 found in {possible_f_g3}")
    min_f_g3 = possible_f_g3[0]
    if min_f_g3 != 8:
        fail_violation(f"Expected min fixed points 8 for commuting g_3, got {min_f_g3}")

    # Verify exact quotients assuming free actions for k=16 derived large sets
    ls3420_z17 = comb(20, 4)
    ls4521_z17 = comb(21, 5)
    ls4521_f21_5 = comb(21, 5)
    ls4521_f21_4 = comb(21, 4)
    if ls3420_z17 % 17 != 0 or ls4521_z17 % 17 != 0:
        fail_violation("Z_17 orbit divisibility failed at k=16")
    if ls4521_f21_5 % 21 != 0 or ls4521_f21_4 % 21 != 0:
        fail_violation("F_21 orbit divisibility failed at k=16")

    return {
        "z21_min_fixed_g3": min_f_g3,
        "z17_ls3420_orbits": ls3420_z17 // 17,
        "z17_ls4521_orbits": ls4521_z17 // 17,
        "f21_ls4521_5orbits": ls4521_f21_5 // 21,
        "f21_ls4521_4orbits": ls4521_f21_4 // 21,
        "k16_catalan": comb(32, 16) // 17,
    }


def run_self_test() -> None:
    """Direction-aware planted-failure and positive-control self-test."""
    # Positive control: valid k=2 witness and exact Delsarte duality
    good_k2 = {
        (0, 1): 0, (2, 3): 0,
        (0, 2): 1, (1, 3): 1,
        (0, 3): 2, (1, 2): 2,
    }
    # 1. Planted violation: tighten even Delsarte upper bound downward by 1/1000 -> MUST fail with code 10
    planted_failed = False
    try:
        verify_delsarte_strong_duality(6, even_bound_shift=Fraction(1, 1000))
    except SystemExit as exc:
        if exc.code == VIOLATION_EXIT:
            planted_failed = True
        else:
            raise SystemExit(f"Unexpected exit code on planted Delsarte violation: {exc.code}")
    if not planted_failed:
        raise SystemExit("Planted Delsarte bound tightening did not trigger VIOLATION")

    # 2. Planted violation on k=2 witness (break rainbow condition on triple (0,1,2))
    bad_k2 = dict(good_k2)
    bad_k2[(0, 2)] = 0
    planted_k2_failed = False
    try:
        verify_k2_witness(bad_k2)
    except SystemExit as exc:
        if exc.code == VIOLATION_EXIT:
            planted_k2_failed = True
        else:
            raise SystemExit(f"Unexpected exit code on planted k=2 violation: {exc.code}")
    if not planted_k2_failed:
        raise SystemExit("Planted k=2 witness fault did not trigger VIOLATION")

    # 3. Positive control: restore valid inputs and verify pass
    triples = verify_k2_witness(good_k2)
    duality = verify_delsarte_strong_duality(6, even_bound_shift=Fraction(0))
    if triples != 4 or duality["checked_count"] != 5:
        raise SystemExit("Positive control returned unexpected counts")

    print("CONTROL_OK")


def main() -> None:
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdős #835 Delsarte and divisibility checks")
    parser.add_argument("--self-test", action="store_true", help="Run planted-violation + positive-control self-test")
    parser.add_argument("--emit-constants", type=str, default=None, help="Path to write constants.json")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return

    good_k2 = {
        (0, 1): 0, (2, 3): 0,
        (0, 2): 1, (1, 3): 1,
        (0, 3): 2, (1, 2): 2,
    }
    triples = verify_k2_witness(good_k2)
    duality = verify_delsarte_strong_duality(30)
    simplex_count = verify_simplex_crosscheck(8)
    prime_ks = verify_steiner_divisibility_sieve(30)
    self_loops = verify_quotient_self_loops(16)
    k16_info = verify_k16_automorphism_refinement()

    lp_k7 = solve_delsarte_simplex_exact(14, 7)
    lp_k9 = solve_delsarte_simplex_exact(18, 9)

    print(f"k=2 witness verified: {triples} rainbow triples (exact)")
    print(
        f"Delsarte LP strong duality verified for k=2..30 ({duality['checked_count']} cases): "
        f"min_even_gap={duality['min_even_gap']} ({float(duality['min_even_gap']):.6f}), "
        f"min_odd_gap={duality['min_odd_gap']} ({float(duality['min_odd_gap']):.6f})"
    )
    print(
        f"Exact rational simplex cross-check passed for k=2..8 ({simplex_count} cases); "
        f"LP(J(14,7))={lp_k7} ({float(lp_k7):.4f}), LP(J(18,9))={lp_k9} ({float(lp_k9):.4f})"
    )
    print(f"Steiner divisibility sieve verified for k=2..30: prime-successor k={prime_ks}")
    print(f"Quotient self-loop obstruction verified across {self_loops} (k, L) pairs (k=2..16)")
    print(
        f"k=16 automorphism refinement: Z_21 min fixed(g_3)={k16_info['z21_min_fixed_g3']} != 2; "
        f"Z_17 free-action quotients LS(3,4,20)={k16_info['z17_ls3420_orbits']}, LS(4,5,21)={k16_info['z17_ls4521_orbits']}; "
        f"F_21 free-action quotients LS(4,5,21) 5-sets={k16_info['f21_ls4521_5orbits']}, 4-sets={k16_info['f21_ls4521_4orbits']}; "
        f"C_16={k16_info['k16_catalan']}"
    )

    if args.emit_constants:
        script_bytes = Path(__file__).read_bytes()
        script_sha = hashlib.sha256(script_bytes).hexdigest()
        payload = {
            "script": Path(__file__).name,
            "script_sha256": script_sha,
            "constants": {
                "K2_TRIPLES": str(triples),
                "DELSARTE_K_MAX": "30",
                "DELSARTE_CASES": str(duality["checked_count"]),
                "SIMPLEX_K_MAX": "8",
                "LP_J14_7_EXACT": str(lp_k7),
                "LP_J14_7_FLOAT": f"{float(lp_k7):.4f}",
                "LP_J18_9_EXACT": str(lp_k9),
                "PRIME_KS_COUNT_30": str(len(prime_ks)),
                "SELF_LOOP_PAIRS": str(self_loops),
                "Z21_MIN_FIXED_G3": str(k16_info["z21_min_fixed_g3"]),
                "Z17_LS3420_ORBITS": str(k16_info["z17_ls3420_orbits"]),
                "Z17_LS4521_ORBITS": str(k16_info["z17_ls4521_orbits"]),
                "F21_LS4521_5ORBITS": str(k16_info["f21_ls4521_5orbits"]),
                "F21_LS4521_4ORBITS": str(k16_info["f21_ls4521_4orbits"]),
                "K16_CATALAN": str(k16_info["k16_catalan"]),
            },
        }
        Path(args.emit_constants).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote constants to {args.emit_constants}")

    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
