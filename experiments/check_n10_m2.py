"""Test F_5 harmonicity on a 10-set (simple pairs, single-R local m(R)=2 extensibility)
and check the unconditional lower bounds N_10 >= 447,588 (first-order) and
N_10 >= 457,092 (second-order, incorporating U_2 <= 45*A).

Note: single-R local m(R)=2 extensibility checks each pair Q independently and does NOT
impose simultaneous compatibility across overlapping irregular 10-sets; in particular it
does NOT imply that 447,588 is optimal (indeed the second-order inequality yields 457,092).

Runs under `python3 -O`, zero assert, with `--self-test`.
"""
from __future__ import annotations

import itertools
import math
import sys
from fractions import Fraction


def fail(msg: str) -> None:
    raise SystemExit(f"CHECK_FAIL: {msg}")


def solve_f5_linear_system(A: list[list[int]], b: list[int]) -> tuple[bool, int]:
    """Solve A x = b over F_5. Returns (has_solution, nullity)."""
    m = len(A)
    n = len(A[0])
    M = [row[:] + [b[i] % 5] for i, row in enumerate(A)]
    pivots = 0
    for col in range(n):
        piv = -1
        for r in range(pivots, m):
            if M[r][col] % 5 != 0:
                piv = r
                break
        if piv == -1:
            continue
        M[pivots], M[piv] = M[piv], M[pivots]
        inv = pow(M[pivots][col] % 5, 3, 5)  # a^3 == a^-1 mod 5
        M[pivots] = [(x * inv) % 5 for x in M[pivots]]
        for r in range(m):
            if r != pivots and M[r][col] % 5 != 0:
                fac = M[r][col] % 5
                row_p = M[pivots]
                row_r = M[r]
                for c in range(col, n + 1):
                    row_r[c] = (row_r[c] - fac * row_p[c]) % 5
        pivots += 1
    for r in range(pivots, m):
        if M[r][n] % 5 != 0:
            return (False, 0)
    return (True, n - pivots)


def build_harmonic_system(pts: list[int]) -> tuple[list[tuple[int, ...]], dict[tuple[int, ...], int], list[list[int]], list[int]]:
    quads = list(itertools.combinations(pts, 4))
    q_idx = {q: i for i, q in enumerate(quads)}
    triples = list(itertools.combinations(pts, 3))
    H_rows = []
    H_rhs = []
    for T in triples:
        row = [0] * len(quads)
        Tset = set(T)
        for y in pts:
            if y not in Tset:
                q = tuple(sorted(T + (y,)))
                row[q_idx[q]] = 1
        H_rows.append(row)
        H_rhs.append(0)
    return quads, q_idx, H_rows, H_rhs


def check_simple_pairs_on_10(pairs: list[tuple[int, int]]) -> tuple[bool, int]:
    X = list(range(10))
    quads, q_idx, H_rows, H_rhs = build_harmonic_system(X)
    A = [r[:] for r in H_rows]
    b = H_rhs[:]
    for a, c in pairs:
        for q in quads:
            if a not in q and c not in q:
                row = [0] * len(quads)
                row[q_idx[q]] = 1
                A.append(row)
                b.append(1)
    return solve_f5_linear_system(A, b)


def test_harmonic_simple_pairs_f5() -> None:
    """Verify F_5 harmonicity simple-pair obstructions, unique K_{1,2} nullity 0,
    single-R local m(R)=2 extension nullities, and both N_10 bounds (447,588 and 457,092)."""
    X = list(range(10))
    quads = list(itertools.combinations(X, 4))
    triples = list(itertools.combinations(X, 3))

    ok1, nul1 = check_simple_pairs_on_10([(0, 1)])
    ok2d, _ = check_simple_pairs_on_10([(0, 1), (2, 3)])
    ok2a, nul2a = check_simple_pairs_on_10([(0, 1), (0, 2)])
    ok3s, _ = check_simple_pairs_on_10([(0, 1), (0, 2), (0, 3)])
    ok3t, _ = check_simple_pairs_on_10([(0, 1), (1, 2), (0, 2)])

    print("F_5 harmonicity on 10-set:")
    print(f"  1 simple pair:       feasible={ok1}, nullity={nul1}")
    print(f"  2 disjoint pairs:    feasible={ok2d} (expected False)")
    print(f"  2 adjacent pairs:    feasible={ok2a}, nullity={nul2a} (expected True, nullity=0)")
    print(f"  3-star K_{{1,3}}:      feasible={ok3s} (expected False)")
    print(f"  triangle K_3:        feasible={ok3t} (expected False)")
    if not (ok1 and (not ok2d) and ok2a and nul2a == 0 and (not ok3s) and (not ok3t)):
        fail(f"F_5 simple-pair check mismatch: ok1={ok1}, ok2d={ok2d}, ok2a={ok2a}, nul2a={nul2a}, ok3s={ok3s}, ok3t={ok3t}")

    # Explicit unique solution g_star for adjacent simple pairs (0,1), (0,2):
    g_star = {}
    for q in quads:
        inter012 = set(q) & {0, 1, 2}
        if len(inter012) == 0 or inter012 == {1} or inter012 == {2}:
            g_star[q] = 1
        elif inter012 == {0}:
            g_star[q] = 4
        else:
            g_star[q] = 0
    for T in triples:
        s = sum(g_star[tuple(sorted(T + (y,)))] for y in X if y not in T) % 5
        if s != 0:
            fail(f"g_star not harmonic at {T}")

    # Single-R local m(R_Q)=2 extensibility (does NOT impose compatibility across overlapping 10-sets):
    for name, Q in [
        ("Q=(1,2) [1 pair]", (1, 2)),
        ("Q=(0,3) [7 pairs]", (0, 3)),
        ("Q=(1,3) [14 pairs]", (1, 3)),
        ("Q=(3,4) [21 pairs]", (3, 4)),
    ]:
        R = [x for x in X if x not in Q]
        Xp = R + [10, 11]
        quads_p, qp_idx, A, b = build_harmonic_system(Xp)
        for q in itertools.combinations(R, 4):
            row = [0] * len(quads_p)
            row[qp_idx[q]] = 1
            A.append(row)
            b.append((1 - g_star[q]) % 5)
        ok, nul = solve_f5_linear_system(A, b)
        print(f"  local single-R m(R_Q)=2 extensibility for {name}: feasible={ok}, nullity={nul}")
        if not ok or nul != 28:
            fail(f"expected local extensibility (True, 28) for {name}, got ({ok}, {nul})")

    c32_8 = math.comb(32, 8)
    n10_first = math.ceil(Fraction(2 * c32_8, 47))
    n10_second = math.ceil(Fraction(88 * c32_8, 2025))
    if n10_first != 447588 or n10_second != 457092:
        fail(f"unexpected N_10 bounds: first={n10_first}, second={n10_second}")
    print(f"First-order incidence bound:  N_10 >= ceil(2*C(32,8)/47)    = {n10_first:,}")
    print(f"Second-order incidence bound: N_10 >= ceil(88*C(32,8)/2025) = {n10_second:,}")


def run_self_test() -> None:
    print("=== Running check_n10_m2 --self-test ===")
    caught = 0
    # 1. Inconsistent linear system x = 1, x = 2 mod 5 must be rejected
    ok, _ = solve_f5_linear_system([[1], [1]], [1, 2])
    if not ok:
        caught += 1
    else:
        fail("self-test 1 failed: inconsistent system accepted")

    # 2. Mutation test: corrupting one value of g_star must break harmonicity
    X = list(range(10))
    quads = list(itertools.combinations(X, 4))
    triples = list(itertools.combinations(X, 3))
    g_mut = {}
    for q in quads:
        inter012 = set(q) & {0, 1, 2}
        if len(inter012) == 0 or inter012 == {1} or inter012 == {2}:
            g_mut[q] = 1
        elif inter012 == {0}:
            g_mut[q] = 4
        else:
            g_mut[q] = 0
    g_mut[(3, 4, 5, 6)] = (g_mut[(3, 4, 5, 6)] + 1) % 5
    broken = any(sum(g_mut[tuple(sorted(T + (y,)))] for y in X if y not in T) % 5 != 0 for T in triples)
    if broken:
        caught += 1
    else:
        fail("self-test 2 failed: harmonicity did not catch mutated g_star")

    # 3. Simple-pair solver must reject 2K_2, K_{1,3}, and K_3 while accepting K_{1,2} with nullity 0
    ok_2k2, _ = check_simple_pairs_on_10([(0, 1), (2, 3)])
    ok_k13, _ = check_simple_pairs_on_10([(0, 1), (0, 2), (0, 3)])
    ok_k3, _ = check_simple_pairs_on_10([(0, 1), (1, 2), (0, 2)])
    ok_k12, nul_k12 = check_simple_pairs_on_10([(0, 1), (0, 2)])
    if (not ok_2k2) and (not ok_k13) and (not ok_k3) and ok_k12 and nul_k12 == 0:
        caught += 1
    else:
        fail("self-test 3 failed: simple-pair solver mismatch")

    # 4. Exact ceiling check for 457,092
    c32_8 = math.comb(32, 8)
    if 457091 * 2025 < 88 * c32_8 <= 457092 * 2025:
        caught += 1
    else:
        fail("self-test 4 failed: ceiling check for 457,092")

    if caught != 4:
        fail(f"expected 4 self-tests passed, got {caught}")
    print("SELF_TEST_PASS: 4/4 logic & mutation checks passed.")


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        run_self_test()
    else:
        test_harmonic_simple_pairs_f5()
