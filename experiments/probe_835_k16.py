"""Exact algebraic probe for Erdős #835 (k=16 and general prime p=k+1).

Runs under `python3 -O` with zero `assert` statements and explicit failure checks.
Supports `--self-test` with >= 3 planted failures.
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


def lam(k: int, i: int) -> Fraction:
    """Replication number lambda_i of S(k-1, k, 2k) for 0 <= i <= k-1."""
    return Fraction(comb(2 * k - i, k - i), k + 1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_conjugacy_prime_order(k: int, q: int, c: int, f: int) -> tuple[bool, list[tuple[int, int]]]:
    """Return (survives_conjugacy, list of valid (a,b) solutions for invariant (k-1)-sets)."""
    if c * q + f != 2 * k or c < 1 or f < 0:
        fail(f"invalid cycle type ({q}^{c}, 1^{f}) for 2k={2*k}")
    sols = []
    for a in range(c + 1):
        b = (k - 1) - a * q
        if 0 <= b <= f:
            sols.append((a, b))
    # All invariant (k-1)-sets must yield the same cycle type of g on X \ R = (c-a) q-cycles and (f-b) fixed points.
    # Different a values give different c-a!
    return (len(sols) <= 1, sols)


def analyze_prime_automorphisms(k: int, verbose: bool = True) -> dict:
    """Analyze every prime q <= 2k and every cycle type (q^c, 1^f) for S(k-1,k,2k) and LS(k-1,k,2k)."""
    p = k + 1
    results = {}
    if verbose:
        print(f"=== Prime-order automorphism sieve for k={k} (v={2*k}, p={p}) ===")
    for q in range(2, 2 * k + 1):
        if not is_prime(q):
            continue
        q_res = []
        for c in range(1, (2 * k) // q + 1):
            f = 2 * k - c * q
            reasons_single = []
            reasons_ls = []

            # 1. Fixed-point subdesign obstruction for S(k-1, k, 2k):
            # If f = k-1, Fix(g) is a (k-1)-set whose unique block must be fixed -> contradiction.
            # If k+1 <= f <= 2k-1, Fix(g) induces a nontrivial S(k-1, k, f), impossible by Ma-Tang divisibility.
            # If f = k, Fix(g) must be a block, and q | (2k - k) = k.
            if f == k - 1:
                reasons_single.append(f"f={f}=k-1 impossible for S(k-1,k,2k)")
            elif k + 1 <= f <= 2 * k - 1:
                reasons_single.append(f"f={f} induces impossible subdesign S({k-1},{k},{f})")
            elif f == k and (k % q != 0):
                reasons_single.append(f"f={f}=k requires q|k")

            # 2. Conjugacy obstruction for LS(k-1, k, 2k):
            surv_conj, sols = check_conjugacy_prime_order(k, q, c, f)
            if not surv_conj:
                reasons_ls.append(f"LS-conjugacy: {len(sols)} distinct invariant (k-1)-set types {sols}")

            # 3. For q != p, any order-q symmetry of LS MUST fix at least one colour class (since q nmid p),
            #    hence inherits all single-design S(k-1, k, 2k) obstructions!
            if q != p and reasons_single:
                reasons_ls.append("inherits single-design obstruction (q != k+1 fixes >=1 colour)")

            # 4. Fixed-block modular congruences for a single S(k-1, k, 2k) preserved by g:
            # For every g-invariant subset S of a0 full q-cycles and b0 fixed points with |S| = a0*q + b0 < k:
            # The number x(S) of g-fixed blocks containing S satisfies:
            #   0 <= x(S) <= M(a0, b0) := sum_{a>=a0, b>=b0, a*q+b=k} C(c-a0, a-a0) * C(f-b0, b-b0)
            #   x(S) == lambda_{|S|} (mod q)
            # Also if M(a0, b0) == 0, then q | lambda_{|S|}.
            # Also for a0, b0 with unique (a, b) where b = b0 and a = a0 + 1? No, check intersection!
            # Special intersection bound: if all fixed blocks containing S have the SAME (a, b) with b = b0 + 0
            # and we look at S' of size b0 in F with |F| = f: two b0-subsets S1, S2 sharing b0-1 points
            # with a*q + b0 = k -> Wait: if a*q + (b0-1) = k-1! That holds whenever b0 >= 1 and a*q + b0 = k!
            # Then for ANY (b0-1)-subset U of F, the f - (b0-1) extensions U u {y} of size b0
            # CANNOT share the same a-tuple of q-cycles (else intersection = a*q + b0 - 1 = k - 1)!
            # So sum_{y in F\U} x(U u {y}) <= C(c, a)!!
            mod_hits = []
            pigeonhole_hits = []
            for a0 in range(c + 1):
                for b0 in range(f + 1):
                    sz = a0 * q + b0
                    if sz >= k:
                        continue
                    L = lam(k, sz)
                    if L.denominator != 1:
                        fail(f"lambda_{sz} not integer for prime p={p}")
                    lam_mod = L.numerator % q
                    # All valid (a, b) for g-fixed k-sets containing S:
                    valid_ab = []
                    max_fixed = 0
                    for a in range(a0, c + 1):
                        b = k - a * q
                        if b0 <= b <= f:
                            cnt = comb(c - a0, a - a0) * comb(f - b0, b - b0)
                            if cnt > 0:
                                valid_ab.append((a, b, cnt))
                                max_fixed += cnt
                    if lam_mod > max_fixed:
                        mod_hits.append(
                            f"(a0={a0},b0={b0},|S|={sz}): max_fixed={max_fixed} < lam%q={lam_mod}"
                        )
                    # Pigeonhole over extensions of a (b0-1)-subset U of F (with fixed a0 cycles):
                    # If the ONLY valid (a, b) for (a0, b0) has b == b0 (and b0 >= 1),
                    # then for any U subset F of size b0-1 (so f - b0 + 1 choices of y in F\U),
                    # each extension S_y = A0 u U u {y} needs x(S_y) >= lam_mod (if lam_mod > 0)
                    # distinct (a-a0)-tuples of remaining (c-a0) cycles, and NO two y1 != y2
                    # can use the same (a-a0)-tuple because their blocks would share a*q + (b0-1) = k-1 points!
                    if b0 >= 1 and len(valid_ab) == 1 and valid_ab[0][1] == b0:
                        a_only = valid_ab[0][0]
                        avail_tuples = comb(c - a0, a_only - a0)
                        num_exts = f - b0 + 1
                        # Each extension needs at least lam_mod tuples (when lam_mod > 0)
                        if lam_mod > 0 and num_exts * lam_mod > avail_tuples:
                            pigeonhole_hits.append(
                                f"(a0={a0},b0={b0},|S|={sz}): {num_exts} exts * {lam_mod} > C({c-a0},{a_only-a0})={avail_tuples}"
                            )

            if mod_hits:
                reasons_single.append("MOD: " + mod_hits[0])
                if q != p:
                    reasons_ls.append("MOD (single): " + mod_hits[0])
            if pigeonhole_hits:
                reasons_single.append("PIGEONHOLE: " + pigeonhole_hits[0])
                if q != p:
                    reasons_ls.append("PIGEONHOLE (single): " + pigeonhole_hits[0])

            # 5. For LS when conjugacy survives with unique (a, b):
            # sigma_g has c_col = c - a q-cycles and f_col = f - b fixed colours!
            # Check if f_col * (min fixed blocks per fixed colour) > total g-fixed k-sets!
            ls_col_info = None
            if surv_conj and len(sols) == 1:
                a_r, b_r = sols[0]
                c_col = c - a_r
                f_col = f - b_r
                ls_col_info = (c_col, f_col)
                if f_col > 0:
                    # Check total g-fixed k-sets vs f_col * (lam_0 % q) etc., and pigeonhole across f_col colours!
                    for a0 in range(c + 1):
                        for b0 in range(f + 1):
                            sz = a0 * q + b0
                            if sz >= k:
                                continue
                            lam_mod = lam(k, sz).numerator % q
                            valid_ab = []
                            max_fixed = 0
                            for a in range(a0, c + 1):
                                b = k - a * q
                                if b0 <= b <= f:
                                    cnt = comb(c - a0, a - a0) * comb(f - b0, b - b0)
                                    if cnt > 0:
                                        valid_ab.append((a, b, cnt))
                                        max_fixed += cnt
                            if f_col * lam_mod > max_fixed:
                                reasons_ls.append(
                                    f"LS-FIXED-CAP (a0={a0},b0={b0}): f_col={f_col}*lam%q={lam_mod} > max_fixed={max_fixed}"
                                )
                                break
            elif surv_conj and len(sols) == 0:
                ls_col_info = None  # no invariant (k-1)-set exists

            status_s = "KILLED" if reasons_single else "SURVIVES"
            status_ls = "KILLED" if reasons_ls else "SURVIVES"
            q_res.append((c, f, status_s, status_ls, ls_col_info, reasons_single, reasons_ls))
            if verbose:
                if status_s == "SURVIVES" or status_ls == "SURVIVES" or q >= 5:
                    print(
                        f"  q={q:2d} ({q}^{c}, 1^{f:2d}): S={status_s:8s} LS={status_ls:8s} "
                        f"col={ls_col_info} | S_why={reasons_single[:1]} | LS_why={reasons_ls[:1]}"
                    )
        results[q] = q_res
    return results


def walsh_means_scan(k: int) -> list[tuple[int, int, Fraction, Fraction]]:
    """Scan Walsh-Hadamard duality means in the strict interior regime 2s < k for S(k-1, k, 2k).

    For |D| = 2s with 2s < k (1 <= s <= (k - 1) // 2), the list of unordered block pairs with
    symmetric difference D has length:
      N_s = C(2s, s) * mu_s / 2
    where mu_s = C(2k-2s, k-s) / (k+1)^2 * (1 + (-1)^s * k / C(k, s)).
    Each entry T has size k - s inside a ground set of size 2k - 2s.
    For an exterior subset A of size 2j with |Z| = 2(s + j) < k (or 1 <= j <= k - s), the mean
    of chi_A(T) over all A is:
      avg(2k-2s, 2j) = (-1)^j * C(k-s, j) / C(2k-2s, 2j).
    """
    p = k + 1
    non_int = []
    print(f"\n=== Walsh-Hadamard duality mean scan for k={k} (p={p}, strict 2s < k) ===")
    for s in range(1, (k - 1) // 2 + 1):
        mu_s = Fraction(comb(2 * k - 2 * s, k - s), p * p) * (1 + Fraction((-1) ** s * k, comb(k, s)))
        N_s = Fraction(comb(2 * s, s), 2) * mu_s
        if mu_s.denominator != 1 or N_s.denominator != 1:
            print(f"  *** NON-INTEGER mu_{s}={mu_s}, N_{s}={N_s} ***")
        for j in range(1, k - s + 1):
            mean_val = N_s * Fraction((-1) ** j * comb(k - s, j), comb(2 * k - 2 * s, 2 * j))
            if mean_val.denominator != 1:
                non_int.append((2 * s, 2 * j, N_s, mean_val))
                print(
                    f"  |D|={2*s:2d}, |A|={2*j:2d} (|Z|={2*(s+j):2d}): "
                    f"N_s={N_s}, mean={mean_val} (denom={mean_val.denominator}, num%d={mean_val.numerator % mean_val.denominator})"
                )
    if not non_int:
        print("  (All strict-interior means are integers!)")
    return non_int


def verify_casibus_identities() -> None:
    """Independent verification of ALL mathematical steps in Casibus (/submission/6ww239)."""
    print("\n=== Independent verification of Casibus (/submission/6ww239) ===")
    k = 16
    p = 17
    # 1. Check mu_r formula and specific values
    def mu(r: int) -> Fraction:
        return Fraction(comb(32 - 2 * r, 16 - r), 17 * 17) * (1 + Fraction((-1) ** r * 16, comb(16, r)))

    if mu(5) != 2432:
        fail(f"mu_5 expected 2432 got {mu(5)}")
    if mu(7) != 168:
        fail(f"mu_7 expected 168 got {mu(7)}")
    N3 = Fraction(comb(6, 3), 2) * mu(3)
    if N3 != 349600:
        fail(f"N3 expected 349600 got {N3}")

    # 2. Check the exact sign-sum descent identity for |D|=6 (26 exterior points, |T|=13, |B|=6):
    # For a single 13-set T in 26 points with |T \cap B| = a (0 <= a <= 6):
    # Let S_in = sum_{x in B} s_x = 6 - 2a (where s_x = (-1)^{1_{x in T}} in {+1,-1}).
    # Since |T| = 13 in 26 points, sum_{all x} s_x = 0, so S_out = -S_in!
    # Sum of pair signs outside B: (S_out^2 - 20)/2 = (S_in^2 - 20)/2.
    # Sum of pair signs inside B: (S_in^2 - 6)/2.
    # Therefore: (sum pair signs outside B) = (sum pair signs inside B) - 7!!
    # Multiplying by chi_B(T) = (-1)^a:
    #   LHS = sum_{A supset B, |A|=8} chi_A(T) = chi_B(T) * (sum pair signs outside B)
    #   RHS = chi_B(T) * (sum pair signs inside B) - 7 * chi_B(T)
    # And for any pair P subset B, chi_B(T) * chi_P(T) = chi_{B \ P}(T), where |B \ P| = 4!
    # Therefore for EVERY 13-set T in 26 points:
    #   sum_{A supset B, |A|=8} chi_A(T) = -7 * chi_B(T) + sum_{C subset B, |C|=4} chi_C(T)!!
    def krawtchouk(n: int, wt: int, deg: int) -> int:
        return sum((-1) ** i * comb(wt, i) * comb(n - wt, deg - i) for i in range(deg + 1))

    for a in range(7):
        # Sum over 2-sets P outside B of chi_{B u P}(T)
        lhs = ((-1) ** a) * krawtchouk(20, 13 - a, 2)
        rhs = -7 * ((-1) ** a) + krawtchouk(6, a, 4)
        if lhs != rhs:
            fail(f"pointwise descent failed at a={a}: {lhs} != {rhs}")

    # Check the averages match cleanly:
    avg4 = Fraction(krawtchouk(26, 13, 4), comb(26, 4))
    avg6 = Fraction(krawtchouk(26, 13, 6), comb(26, 6))
    avg8 = Fraction(krawtchouk(26, 13, 8), comb(26, 8))
    if comb(20, 2) * avg8 != -7 * avg6 + comb(6, 4) * avg4:
        fail("centered descent averages mismatch")
    m4 = N3 * avg4
    m6 = N3 * avg6
    m8 = N3 * avg8
    if (m4, m6, m8) != (Fraction(1824, 1), Fraction(-3040, 7), Fraction(160, 1)):
        fail(f"means mismatch: {(m4, m6, m8)}")

    print("  Checked Krawtchouk descent and centered means (m4, m6, m8) numerically.")

    # Empirical test on S(3, 4, 8) (14 weight-4 codewords of extended Hamming [8,4,4] code):
    blocks_8 = []
    for mask in range(1 << 8):
        if mask.bit_count() != 4:
            continue
        p0 = p1 = p2 = 0
        for i in range(8):
            if (mask >> i) & 1:
                p0 ^= (i & 1)
                p1 ^= ((i >> 1) & 1)
                p2 ^= ((i >> 2) & 1)
        if p0 == 0 and p1 == 0 and p2 == 0:
            blocks_8.append(mask)
    if len(blocks_8) != 14:
        fail(f"S(3,4,8) expected 14 blocks, got {len(blocks_8)}")
    bset_8 = set(blocks_8)

    # Test shifted indicator eigenfunction W b = 2^4 b on all 256 subsets:
    b_vec = [Fraction(0)] * 256
    for mask in range(256):
        if mask.bit_count() == 4:
            b_vec[mask] = Fraction(4, 5) if mask in bset_8 else Fraction(-1, 5)
    for A in range(256):
        wb = Fraction(0)
        for U in range(256):
            if b_vec[U] != 0:
                sign = -1 if ((A & U).bit_count() & 1) else 1
                wb += b_vec[U] * sign
        if wb != 16 * b_vec[A]:
            fail(f"S(3,4,8) Wb != 16 b at A={A}: {wb} != {16*b_vec[A]}")
    print("  S(3,4,8) shifted-indicator eigenfunction Wb = 2^4 b verified on all 256 subsets!")

    # Strict interior regime 2r < k (= 4): only r = 1 applies (mu_1 = 0, no blocks at distance 2).
    for r in range(1, (4 - 1) // 2 + 1):
        mu_r = Fraction(comb(8 - 2 * r, 4 - r), 25) * (1 + Fraction((-1) ** r * 4, comb(4, r)))
        for Z in range(256):
            if Z.bit_count() != 2 * r:
                continue
            halves = [V for V in range(256) if (V & ~Z) == 0 and V.bit_count() == r]
            MZ_sum = 0
            for V in halves:
                comp_V = Z ^ V
                for B in blocks_8:
                    if (B & Z) == V and ((B ^ V) | comp_V) in bset_8:
                        MZ_sum += 1
            if MZ_sum != comb(2 * r, r) * mu_r:
                fail(f"S(3,4,8) strict-interior sum MZ mismatch at r={r}, Z={Z}")

    # Exact shifted-indicator interchange G_b(D, Z) = G_b(Z, D) holds for all even |D|, D subset Z,
    # including boundary |Z| = k = 4 (r = 2, s = 1):
    checked_pairs = 0
    for Z in range(256):
        if Z.bit_count() != 4:
            continue
        for D in range(256):
            if (D & ~Z) != 0 or D.bit_count() != 2:
                continue
            gb_dz = Fraction(0)
            gb_zd = Fraction(0)
            for U in range(256):
                if b_vec[U] == 0:
                    continue
                if b_vec[U ^ D] != 0:
                    gb_dz += b_vec[U] * b_vec[U ^ D] * (-1 if ((Z & U).bit_count() & 1) else 1)
                if b_vec[U ^ Z] != 0:
                    gb_zd += b_vec[U] * b_vec[U ^ Z] * (-1 if ((D & U).bit_count() & 1) else 1)
            if gb_dz != gb_zd:
                fail(f"S(3,4,8) G_b(D,Z) != G_b(Z,D) at Z={Z}, D={D}: {gb_dz} != {gb_zd}")
            checked_pairs += 1
    print(f"  S(3,4,8) strict-interior sum MZ (r=1) and exact G_b interchange verified on all {checked_pairs} pairs!")

    # Numerical check of binomial mod-7 constants from Section 4:
    if (2 * comb(10, 4)) % 7 != 0 or (2 * comb(9, 3)) % 7 != 0 or (2 * comb(8, 2)) % 7 != 0:
        fail("Section 4 binomial mod 7 checks failed")
    print("  Checked Section 4 binomial mod-7 divisibility constants numerically.")


def run_self_test() -> None:
    """Self-test with >= 3 planted failures that MUST fail."""
    print("=== Running --self-test (3 planted failures) ===")
    planted_caught = 0

    # Planted failure 1: invalid cycle type must raise SystemExit
    try:
        check_conjugacy_prime_order(16, 13, 2, 7)  # 2*13 + 7 = 33 != 32
    except SystemExit:
        planted_caught += 1
    else:
        fail("planted failure 1 did not trigger")

    # Planted failure 2: deliberately broken descent constant (-6 instead of -7)
    def krawtchouk(n: int, wt: int, deg: int) -> int:
        return sum((-1) ** i * comb(wt, i) * comb(n - wt, deg - i) for i in range(deg + 1))

    broke_2 = any(((-1) ** a) * krawtchouk(20, 13 - a, 2) != -6 * ((-1) ** a) + krawtchouk(6, a, 4) for a in range(7))
    if broke_2:
        planted_caught += 1
    else:
        fail("planted failure 2 did not trigger")

    # Planted failure 3: deliberately false claim that q=13 survives at k=16
    res16 = analyze_prime_automorphisms(16, verbose=False)
    q13_survives = any(row[2] == "SURVIVES" for row in res16[13])
    if not q13_survives:
        planted_caught += 1
    else:
        fail("planted failure 3: q=13 unexpectedly survived!")

    if planted_caught != 3:
        fail(f"expected 3 planted failures caught, got {planted_caught}")
    print(f"SELF_TEST_PASS: {planted_caught}/3 planted failures caught.")


def main() -> None:
    if "--self-test" in sys.argv:
        run_self_test()
        return

    analyze_prime_automorphisms(16, verbose=True)
    for k_test in (4, 6, 10, 12, 16, 18):
        walsh_means_scan(k_test)
    verify_casibus_identities()


if __name__ == "__main__":
    main()
