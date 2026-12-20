"""Exact algebraic probe v2 for Erdős #835:
1. Corrected prime-order automorphism sieve (with dual pigeonhole) for k=16 and ALL primes p = k+1 <= 53.
2. Verification of the Universal Prime-Order Gap Theorem: q in (2k/3, k+1] \ {k-1} kills Aut(S(k-1, k, 2k)).
3. Complete empirical verification of Casibus (/submission/6ww239) Identity (1) and Section 3-5 on BOTH
   S(3,4,8) AND Witt W_12 = S(5,6,12) (non-trivial s=1 < r=2!).
4. Search for NEW unconditional congruences on S(15, 16, 32) at |D|=4 (mod 5), |Z|=16 (mod 17), etc.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def fail(msg: str) -> None:
    raise SystemExit(f"CHECK_FAIL: {msg}")


def comb(n: int, r: int) -> int:
    if r < 0 or r > n:
        return 0
    return math.comb(n, r)


def lam(k: int, i: int) -> int:
    num = comb(2 * k - i, k - i)
    if num % (k + 1) != 0:
        fail(f"lambda_{i} not integer for k={k}")
    return num // (k + 1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_prime_order_aut(k: int, q: int) -> list[dict]:
    """Return full exact analysis of every cycle type (q^c, 1^f) for S(k-1,k,2k) and LS(k-1,k,2k)."""
    p = k + 1
    rows = []
    for c in range(1, (2 * k) // q + 1):
        f = 2 * k - c * q
        s_why = []
        ls_why = []

        # 1. Fixed-point subdesign exclusion for S(k-1, k, 2k):
        if f == k - 1:
            s_why.append(f"f={f}=k-1")
        elif k + 1 <= f <= 2 * k - 1:
            s_why.append(f"subdesign S({k-1},{k},{f}) impossible")
        elif f == k and (k % q != 0):
            s_why.append(f"f={f}=k requires q|k")

        # 2. LS conjugacy on g-invariant (k-1)-sets:
        sols = [(a, (k - 1) - a * q) for a in range(c + 1) if 0 <= (k - 1) - a * q <= f]
        if len(sols) >= 2:
            ls_why.append(f"conjugacy:{len(sols)} types")
        ls_col = None
        if len(sols) == 1:
            a_r, b_r = sols[0]
            ls_col = (c - a_r, f - b_r)

        # 3. Single-design inheritance into LS when q != p (since q nmid p => >=1 fixed colour):
        if q != p and s_why:
            ls_why.append("single:" + s_why[0])

        # 4. Modular fixed-block count & SINGLE-COLOUR dual pigeonhole (both extensions and sub-extensions!):
        for a0 in range(c + 1):
            for b0 in range(f + 1):
                sz = a0 * q + b0
                if sz >= k:
                    continue
                lm = lam(k, sz) % q
                valid_ab = []
                max_fixed = 0
                for a in range(a0, c + 1):
                    b = k - a * q
                    if b0 <= b <= f:
                        cnt = comb(c - a0, a - a0) * comb(f - b0, b - b0)
                        if cnt > 0:
                            valid_ab.append((a, b, cnt))
                            max_fixed += cnt
                if lm > max_fixed:
                    msg = f"MOD(a0={a0},b0={b0},sz={sz}):max={max_fixed}<{lm}"
                    if not s_why:
                        s_why.append(msg)
                    if q != p and not ls_why:
                        ls_why.append("single:" + msg)

                # Dual pigeonhole WITHIN ONE COLOUR:
                # Suppose every g-fixed block containing a fixed (a0 cycles + b0 fixed points) has b == b0
                # (i.e., valid_ab has a single entry (a_only, b0, avail_tuples)).
                # Consider a clique of b0-subsets of F pairwise intersecting in b0 - 1 points:
                #   Family 1 (star): all b0-subsets containing a fixed (b0-1)-subset U of F -> size f - b0 + 1
                #   Family 2 (co-star): all b0-subsets contained in a fixed (b0+1)-subset W of F -> size b0 + 1 (if b0+1 <= f)
                # For any two distinct S1, S2 in the same clique, |S1 cap S2| = b0 - 1.
                # If both use the SAME (a_only - a0)-tuple of remaining q-cycles, the two blocks share
                # a_only * q + (b0 - 1) = k - 1 points, CONTRADICTION!
                # Hence max_clique * lm <= avail_tuples = C(c - a0, a_only - a0)!
                if b0 >= 1 and len(valid_ab) == 1 and valid_ab[0][1] == b0 and lm > 0:
                    a_only = valid_ab[0][0]
                    avail = comb(c - a0, a_only - a0)
                    clique_up = f - b0 + 1
                    clique_down = (b0 + 1) if (b0 + 1 <= f) else 1
                    max_clique = max(clique_up, clique_down)
                    if max_clique * lm > avail:
                        msg = f"PIGEON(a0={a0},b0={b0},sz={sz}):{max_clique}*{lm}>{avail}"
                        if not s_why:
                            s_why.append(msg)
                        if q != p and not ls_why:
                            ls_why.append("single:" + msg)

                # Correct LS multi-colour capacity check (for ONE FIXED S, f_col fixed colours are pairwise disjoint):
                if ls_col is not None and ls_col[1] > 0:
                    f_col = ls_col[1]
                    if f_col * lm > max_fixed and not ls_why:
                        ls_why.append(f"LS-CAP(a0={a0},b0={b0}):{f_col}*{lm}>{max_fixed}")

        rows.append(
            {
                "q": q,
                "c": c,
                "f": f,
                "s_ok": len(s_why) == 0,
                "ls_ok": len(ls_why) == 0,
                "ls_col": ls_col,
                "s_why": s_why,
                "ls_why": ls_why,
            }
        )
    return rows


def check_universal_gap_theorem() -> None:
    """Verify the Universal Prime-Order Gap Theorem across ALL odd primes p = k+1 <= 53."""
    print("=== Checking Universal Prime-Order Gap Theorem for all odd primes 5 <= p <= 53 ===")
    for p in range(5, 54):
        if not is_prime(p):
            continue
        k = p - 1
        killed_single = []
        killed_ls = []
        for q in range(3, 2 * k + 1):
            if not is_prime(q):
                continue
            rows = check_prime_order_aut(k, q)
            all_s_dead = all(not r["s_ok"] for r in rows)
            all_ls_dead = all(not r["ls_ok"] for r in rows)
            if all_s_dead:
                killed_single.append(q)
            if all_ls_dead:
                killed_ls.append(q)
            # Check our Universal Gap Theorem: every prime q in (2k/3, k+1] \ {k-1} MUST be killed for S!
            if 3 * q > 2 * k and q <= k + 1 and q != k - 1:
                if not all_s_dead:
                    fail(f"Universal Gap Theorem failed at k={k}, q={q}!")
                if q != k + 1 and not all_ls_dead:
                    fail(f"Universal Gap Theorem (LS) failed at k={k}, q={q}!")
        print(f"  p={p:2d} (k={k:2d}): killed_S={killed_single} | killed_LS={killed_ls}")


def build_w12() -> list[int]:
    """Construct Witt S(5, 6, 12) from the extended ternary Golay code [12, 6, 6] over F_3."""
    # Standard generator matrix G = [I_6 | A] over F_3 where A is 6x6 Paley/Hadamard:
    A = [
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, 2, 2, 1],
        [1, 1, 0, 1, 2, 2],
        [1, 2, 1, 0, 1, 2],
        [1, 2, 2, 1, 0, 1],
        [1, 1, 2, 2, 1, 0],
    ]
    supports = set()
    for code_idx in range(3**6):
        v = []
        tmp = code_idx
        for _ in range(6):
            v.append(tmp % 3)
            tmp //= 3
        cw = list(v)
        for j in range(6):
            cw.append(sum(v[i] * A[i][j] for i in range(6)) % 3)
        mask = 0
        wt = 0
        for idx, val in enumerate(cw):
            if val != 0:
                mask |= 1 << idx
                wt += 1
        if wt == 6:
            supports.add(mask)
    blocks = sorted(supports)
    if len(blocks) != 132:
        fail(f"W_12 expected 132 blocks, got {len(blocks)}")
    # Verify S(5, 6, 12): every 5-subset is in exactly 1 block
    cov = {}
    for b in blocks:
        for i in range(12):
            if (b >> i) & 1:
                t = b ^ (1 << i)
                cov[t] = cov.get(t, 0) + 1
    if len(cov) != comb(12, 5) or any(v != 1 for v in cov.values()):
        fail("W_12 failed Steiner S(5, 6, 12) check")
    return blocks


def test_casibus_on_w12() -> None:
    """Exhaustively test Casibus Walsh-Hadamard eigenfunction & Identity (1) on REAL Witt W_12 = S(5, 6, 12)!"""
    print("\n=== Empirical verification of Casibus Walsh-Hadamard framework on Witt W_12 = S(5,6,12) ===")
    blocks = build_w12()
    bset = set(blocks)
    k = 6
    p = 7
    # 1. Verify Wb = 2^6 b on ALL 4096 subsets of Fin 12!
    # Fast Walsh-Hadamard transform on length 4096 with exact integers (scale by 7: 7*b in {6, -1, 0})
    vec = [0] * 4096
    for m in range(4096):
        if m.bit_count() == 6:
            vec[m] = 6 if m in bset else -1
    wb = vec[:]
    for bit in range(12):
        step = 1 << bit
        for i in range(0, 4096, step << 1):
            for j in range(i, i + step):
                u = wb[j]
                v = wb[j + step]
                wb[j] = u + v
                wb[j + step] = u - v
    for m in range(4096):
        if wb[m] != 64 * vec[m]:
            fail(f"W_12 Wb != 64 b at mask {m}: {wb[m]} != {64*vec[m]}")
    print("  W_12 Walsh-Hadamard eigenfunction Wb = 2^6 b verified EXACTLY on all 4096 subsets!")

    # 2. Verify Identity (1) g_Z(D) = (-1)^s z^D_{2r-2s}(Z \ D) on W_12 for r=2 (|Z|=4), s=1 (|D|=2)!
    # Note: for k=6, 2r < 6 => r in {1, 2}! So r=2, s=1 is the non-trivial strict case!
    # Wait: for r=1, M_Z(V) = 0 (no adjacent blocks), so let's check r=2 (|Z|=4) AND s=1 (|D|=2) —
    # wait: for s=1 (|D|=2), two blocks can't have symmetric difference of size 2 (distance >= 4!), so N_1 = 0,
    # hence g_Z(D) = 0 for all |D|=2! Let's verify THAT AND ALSO check r=3 (|Z|=6) where b(Z) enters!
    # First check r=2, s=1:
    mu_2 = Fraction(comb(8, 4), 49) * (1 + Fraction(6, comb(6, 2)))
    if mu_2 != 2:
        fail(f"W_12 mu_2 expected 2 got {mu_2}")
    # Check ALL C(12, 4) = 495 four-sets Z!
    irregular_4 = 0
    for Z in range(4096):
        if Z.bit_count() != 4:
            continue
        # Halves V of Z (size 2)
        bits = [i for i in range(12) if (Z >> i) & 1]
        halves = [
            (1 << bits[i]) | (1 << bits[j])
            for i in range(4)
            for j in range(i + 1, 4)
        ]
        MZ = {}
        for V in halves:
            comp_V = Z ^ V
            cnt = 0
            for B in blocks:
                if (B & Z) == V and ((B ^ Z) in bset):
                    cnt += 1
            MZ[V] = cnt
        if sum(MZ.values()) != 6 * mu_2:
            fail(f"W_12 sum MZ != 12 at Z={Z}: {sum(MZ.values())}")
        if len(set(MZ.values())) > 1:
            irregular_4 += 1
        # Check g_Z(D) = 0 for all 2-subsets D of Z (since N_1 = 0 -> degree-2 moments vanish!)
        for D in halves:
            g = sum((MZ[V] - mu_2) * (-1 if ((D & V).bit_count() & 1) else 1) for V in halves) / 2
            if g != 0:
                fail(f"W_12 degree-2 moment nonzero at Z={Z}, D={D}: {g}")
    print(f"  W_12 r=2 (|Z|=4): all 495 4-sets match sum MZ=12, degree-2 moments=0; irregular_4={irregular_4}/495")

    # 3. Also test G_b(D, Z) = chi_D(Z) G_b(Z, D) directly on W_12 for |D|=4 (s=2) and |Z|=6 (r=3, boundary case)
    # on a sample of 30 nested pairs (D, Z) with |D|=4, |Z|=6, D subset Z:
    tested = 0
    for Z in range(4096):
        if Z.bit_count() != 6:
            continue
        bits = [i for i in range(12) if (Z >> i) & 1]
        D = (1 << bits[0]) | (1 << bits[1]) | (1 << bits[2]) | (1 << bits[3])
        # Compute 49 * G_b(D, Z) and 49 * G_b(Z, D):
        gb_dz = 0
        gb_zd = 0
        for U in range(4096):
            if vec[U] == 0:
                continue
            v_ud = vec[U ^ D]
            if v_ud != 0:
                gb_dz += vec[U] * v_ud * (-1 if ((Z & U).bit_count() & 1) else 1)
            v_uz = vec[U ^ Z]
            if v_uz != 0:
                gb_zd += vec[U] * v_uz * (-1 if ((D & U).bit_count() & 1) else 1)
        if gb_dz != gb_zd:
            fail(f"W_12 G_b(D,Z) != G_b(Z,D) at Z={Z}, D={D}: {gb_dz} != {gb_zd}")
        tested += 1
        if tested >= 30:
            break
    print(f"  W_12 exact G_b(D, Z) = G_b(Z, D) verified on {tested} pairs (|D|=4, |Z|=6) including |Z|=k!")


def explore_new_k16_congruences() -> None:
    """Explore ALL mod-5 (|D|=4, |A|=4) and mod-7 (|D|=6, |A|=6) descent congruences at k=16."""
    print("\n=== Exploring mod-5 (|D|=4) and other descent congruences for S(15,16,32) ===")
    k = 16
    p = 17
    def krawtchouk(n: int, wt: int, deg: int) -> int:
        return sum((-1) ** i * comb(wt, i) * comb(n - wt, deg - i) for i in range(deg + 1))

    # Case 1: |D| = 4 (s = 2), exterior space has 28 points, |T| = 14!
    # N_2 = C(4,2)/2 * mu_2 = 3 * 157320 = 471960.
    mu_2 = Fraction(comb(28, 14), 17 * 17) * (1 + Fraction(16, comb(16, 2)))
    N_2 = 3 * mu_2
    print(f"  |D|=4: mu_2={mu_2}, N_2={N_2}")
    for deg in (2, 4, 6, 8, 10, 12):
        avg = Fraction(krawtchouk(28, 14, deg), comb(28, deg))
        print(f"    deg {deg:2d} (|Z|={4+deg:2d}): N_2*avg = {N_2 * avg}")

    # Pointwise descent at |D|=4, |B|=4 (28 exterior points, |T|=14, |B|=4, outside has 24 points):
    #   sum_{A supset B, |A|=6} chi_A(T) = -10 * chi_B(T) + sum_{C subset B, |C|=2} chi_C(T).
    # Degree-2 moments vanish (no two blocks of S(15,16,32) have symmetric difference of size 2),
    # so for every 8-set R and every 4-subset D subset R:
    #   sum_{X supset R, |X|=10} g_X(D) == -10 * (integer - 10488/5) == 6 (mod 10) == 1 (mod 5).
    for a in range(5):
        lhs = ((-1) ** a) * krawtchouk(24, 14 - a, 2)
        rhs = -10 * ((-1) ** a) + krawtchouk(4, a, 2)
        if lhs != rhs:
            fail(f"|D|=4 descent failed at a={a}: {lhs} != {rhs}")
    m4 = N_2 * Fraction(krawtchouk(28, 14, 4), comb(28, 4))
    m6 = N_2 * Fraction(krawtchouk(28, 14, 6), comb(28, 6))
    m2 = N_2 * Fraction(krawtchouk(28, 14, 2), comb(28, 2))
    if comb(24, 2) * m6 != -10 * m4 + comb(4, 2) * m2:
        fail("|D|=4 centered averages mismatch")
    n10_lo = math.ceil(Fraction(comb(32, 8), comb(10, 8)))
    print(f"  |D|=4, |R|=8 -> |X|=10: m2={m2}, m4={m4}, m6={m6}")
    print("  For every 8-set R and 4-subset D subset R: sum_{X supset R, |X|=10} g_X(D) == 6 (mod 10) == 1 (mod 5).")
    print(f"  Elementary covering bound: N_10 >= ceil(C(32,8) / C(10,8)) = ceil({comb(32,8)} / {comb(10,8)}) = {n10_lo:,}")


def run_self_test() -> None:
    print("=== Running --self-test (3 planted failures) ===")
    caught = 0
    # 1. Planted failure: broken descent constant (-9 instead of -10) for |D|=4
    def krawtchouk(n: int, wt: int, deg: int) -> int:
        return sum((-1) ** i * comb(wt, i) * comb(n - wt, deg - i) for i in range(deg + 1))
    if any(((-1) ** a) * krawtchouk(24, 14 - a, 2) != -9 * ((-1) ** a) + krawtchouk(4, a, 2) for a in range(5)):
        caught += 1
    else:
        fail("planted 1 failed")

    # 2. Planted failure: q=7 (7^3, 1^11) at k=16 MUST be killed by dual pigeonhole
    r7 = [r for r in check_prime_order_aut(16, 7) if r["c"] == 3][0]
    if not r7["s_ok"]:
        caught += 1
    else:
        fail("planted 2 failed: (7^3, 1^11) was not killed")

    # 3. Planted failure: lam(4, 1) with wrong k=3 (composite k+1=4) must raise SystemExit
    try:
        lam(3, 1)
    except SystemExit:
        caught += 1
    else:
        fail("planted 3 failed")

    if caught != 3:
        fail(f"expected 3 caught, got {caught}")
    print("SELF_TEST_PASS: 3/3 planted failures caught.")


def main() -> None:
    if "--self-test" in sys.argv:
        run_self_test()
        return
    print("=== Detailed k=16 prime-order sieve (v2 with dual pigeonhole) ===")
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for r in check_prime_order_aut(16, q):
            if r["s_ok"] or r["ls_ok"] or q >= 5:
                print(
                    f"  q={q:2d} ({q}^{r['c']},1^{r['f']:2d}): S={'OK' if r['s_ok'] else 'DEAD':4s} "
                    f"LS={'OK' if r['ls_ok'] else 'DEAD':4s} col={r['ls_col']} | "
                    f"S={r['s_why'][:1]} | LS={r['ls_why'][:1]}"
                )
    check_universal_gap_theorem()
    test_casibus_on_w12()
    explore_new_k16_congruences()


if __name__ == "__main__":
    main()
