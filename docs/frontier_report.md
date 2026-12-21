# Erdős Problem #835 — Structural Obstructions for `k = 16` and Prime `p = k + 1`

- **Status**: **Conditional structural obstructions and unconditional design-level bounds verified in pure-kernel Lean 4**. Neither `¬ Property 16` (`χ(J(32, 16)) ≥ 18`) nor a 17-colouring of `J(32, 16)` is established; both `k = 16` and general Erdős Problem #835 (`∃ k > 2, Property k`) remain **OPEN**.
- **Toolchain**: `leanprover/lean4:v4.34.1`, Mathlib `v4.34.1` (pinned in `lake-manifest.json`).
- **Verification**: Full `lake build`, `leanchecker` kernel replay across all 7 submodules, and out-of-band axiom audits on 29 headline theorems (`Classical.choice`, `Quot.sound`, `propext` only; zero `sorry`, `admit`, `native_decide`, or compiler warnings).

---

## 1. Problem Context and Prior-Work Accounting

Erdős Problem #835 asks whether there exists `k > 2` such that the `k`-subsets of `Fin (2 * k)` can be `(k + 1)`-coloured so that every `(k + 1)`-subset sees all `k + 1` colours (`Erdos835.Property k`), equivalently whether `χ(J(2k, k)) = k + 1`, equivalently whether there exists a large set `LS(k - 1, k, 2k)` partitioning all `k`-subsets of a `2k`-set into `k + 1` pairwise disjoint Steiner systems `S(k - 1, k, 2k)`.

### Prior work and attribution

- **Composite `k + 1`**: Ruled out by Ma–Tang (`PALOMAR-2026-11-01-000008`, `FormalConjectures` PR #7659); the Johnson independence bound `indepNum_johnson_le_johnsonBound` is registered at `PALOMAR-2026-11-06-000013` (PR #7790).
- **Small cases `3 ≤ k ≤ 15`**: Known closed (`k = 4` corresponds to `S(3, 4, 8)` and `k = 6` to the small Witt design `W_12 = S(5, 6, 12)` — distinct from the large Witt design `W_24 = S(5, 8, 24)` — with classical intersection-number / non-existence of large sets results; `k = 10, 12` are addressed in `ElVec1o/erdos835-paper`, `EuclidProofs/euclid-erdos-835`, and `FormalConjectures` open PR #8338). The smallest open case is **`k = 16`** (`k + 1 = 17` prime; `J(32, 16)`, 17 disjoint `S(15, 16, 32)` designs).
- **Automorphism obstructions at `k = 16` and general `4 ∣ k`**:
  - Earlier September 2026 notes summarized on `erdosproblems.ai/wiki/problems/set_systems/E0835` already record large-prime exclusions at `k = 16`, single-design `PGL` exclusions, and complement-closure arguments.
  - Yi Yu's notes (Zenodo 24702043 and 24702045, dated 30 November 2026, posted 1 December 2026; written proofs, not formalized) prove that for even `k ≥ 4` every nonidentity symmetry involution is fixed-point-free and colour-fixing, possible only if `k ≡ 2 (mod 4)` and `k ∉ {10, 18}`, so the symmetry group has odd order when `4 ∣ k`; they also bound the `2`-subgroups for `k ≡ 2 (mod 8)`. The odd-order statement is contribution 5 below, which is therefore a Lean 4 formalization of an earlier posted result.
  - Aleznox (`Aleznox/erdos-835`; EPAD submissions `qeqmx9` and `kyjrfw`, 20 December 2026, the first three minutes before this repository's submission per the tracker review) obtained by hand the same `k = 16` order restriction (order dividing 15, 17 or 21) and the involution exclusion for `4 ∣ k`. These two results are concurrent rediscoveries here.
  - Note: on 2026-12-20 the live problem page, the Zenodo texts and PR #8338 were not fetched; the Zenodo texts were read on 2026-12-21, the others were not.
- **Walsh–Hadamard irregularity counts on `S(15, 16, 32)`**:
  - An unverified 2026-12-20 EPAD submission (`/submission/6ww239`, Carlos Ibáñez Sánchez) derives `608 N_14 + 231 N_10 ≥ 10 C(32, 12)` via a mod-7 descent congruence, leaving `N_10 = 0` open.

### Summary of contributions in this package

This package does not re-formalize composite `k + 1`, `johnsonBound`, or `k ≤ 15`. It provides:
1. **Universal Lean 4 formalizations & generalizations** of automorphism obstructions (colour-fixing rigidity, prime cutoff `q > k + 1`, Universal Prime-Order Gap for odd prime `p = k + 1 ≥ 5`, shift-and-reflection dihedral exclusion for all even `k ≥ 4`, involution exclusion for all `4 ∣ k`, faithful `S_{2^m+1}` embedding for all `m ≥ 2`).
2. **Complete Sylow-and-cycle-type order restrictions for `k = 16`** in Lean 4: unique prime cycle types, squarefreeness (`∣ 1785`), normalizer obstructions (`5 ∤ |N_G(P_7)|`, `|N_G(P_17)| = 17`), restriction of `|AutColoring 16 c|` to the **7-element candidate set `{1, 3, 5, 7, 15, 17, 21}`**, noncommutativity at order 21 (ruling out `C_21`), and a **Global Fixed Point Theorem** on `Fin 32`. Realizability of any candidate order remains open.
3. **Unconditional Walsh–Hadamard irregularity lower bound on `N_10` alone** in Lean 4: independent formalization of the `/submission/6ww239` mod-7 congruence, a mod-5 covering congruence (`∑ g_X(D) ≡ 1 (mod 5)`), a mod-5 harmonic simple-pair graph obstruction (`≤ 2` simple pairs per irregular 10-set), and a second-order double-counting deduction yielding **`N_10 ≥ ⌈88 C(32, 8) / 2025⌉ = 457,092`** for EVERY `S(15, 16, 32)` (closing the `N_10 = 0` gap).

---

## 2. Formalized Lean 4 Theorems (`Erdos835`)

### Statement fidelity and non-vacuity

`Erdos835.Property` in `Erdos835/Defs.lean` is mathematically identical to `FormalConjectures.ErdosProblems.835.Property` (differing only by whitespace `k + 1` vs `k+1`, and sharing the `Erdos835` namespace, so importing both directly into one file would require qualification). `Erdos835/Witnesses.lean` gives constructive pure-kernel witnesses `Erdos835.property_two : Property 2` and `Erdos835.steiner_1_2_4_exists`, confirming small-case non-vacuity of the definitions (`k = 16` existence remains open).

### Suite A — Universal & `k = 16` Automorphism Obstructions (`Automorphisms.lean`, `Classification16.lean`)

1. **Colour-fixing prime-order rigidity** (`Erdos835.colorFixing_prime_order_dvd_and_fpf`):
   Every prime-order element of `ColorFixingSubgroup k c` has `q ∣ k` and acts fixed-point-freely on `Fin (2 * k)`.
2. **Upper prime cutoff for all `k ≥ 1`** (`Erdos835.autColoring_no_prime_gt_succ`):
   No prime `q > k + 1` divides `|AutColoring k c|`. At `k = 16`, eliminates `q ∈ {19, 23, 29, 31}` (ruling out cyclic `Z_31 + 1`, `AGL(1, 31)`, and `PGL(2, 31)` for any admissible 17-colouring).
3. **Universal Prime-Order Gap** (`Erdos835.autSteiner_universal_prime_gap`, `Erdos835.autColoring_universal_prime_gap`):
   For every odd prime `p = k + 1 ≥ 5`, no prime `q ∈ (2k/3, k + 1] \ {k - 1}` divides `|AutSteiner B|` (sharp at `W_12`, where `k = 6, q = 5 = k - 1`). At `k = 16`, eliminates `q ∈ {11, 13, 17}` for any single `S(15, 16, 32)` (`Erdos835.k16_autSteiner_prime_exclusions`) and `q ∈ {11, 13}` for any admissible 17-colouring.
4. **Universal Dihedral Action Obstruction** (`Erdos835.autSteiner_no_dihedral`):
   For every even `k ≥ 4`, no single `S(k - 1, k, 2k)` admits the specific shift-and-reflection dihedral action of `D_{2k - 1}` on `0 .. 2k - 2` fixing the extra point `2k - 1`. At `k = 16`, this excludes the standard point-fixing `D_31` action (and hence standard `AGL(1, 31)` and `PGL(2, 31)` actions containing it) even for a single `S(15, 16, 32)`.
5. **Involution exclusion for all `4 ∣ k`** (`Erdos835.autColoring_odd_order_of_four_dvd`):
   For every `k ≥ 4` with `4 ∣ k`, `|AutColoring k c|` is odd (proved via conjugacy fixed-point counting, transversal inclusion–exclusion, and complement closure). The statement was posted earlier by Yi Yu (Zenodo 24702043/24702045, 1 December 2026) and was obtained concurrently by Aleznox (20 December 2026); only the Lean 4 proof is new here.
6. **Faithful colour embedding for all powers of two** (`Erdos835.colorPermHom_injective_of_pow_two`):
   For every `m ≥ 2`, `colorPermHom : AutColoring (2^m) c →* Equiv.Perm (Fin (2^m + 1))` is injective.
7. **Prime candidate set and unique cycle types at `k = 16`** (`Erdos835.k16_autColoring_prime_dvd_mem`, `Erdos835.k16_autColoring_unique_fix_card`):
   Every prime `q ∣ |AutColoring 16 c|` satisfies `q ∈ {3, 5, 7, 17}`, with unique fixed-point counts:
   - `q = 3 ⇒ |Fix| = 2` (cycle type `3^10 1^2`),
   - `q = 5 ⇒ |Fix| = 2` (cycle type `5^6 1^2`),
   - `q = 7 ⇒ |Fix| = 4` (cycle type `7^4 1^4`),
   - `q = 17 ⇒ |Fix| = 15` (cycle type `17^1 1^15`).
8. **Squarefreeness & divisibility** (`Erdos835.k16_autColoring_no_sq_dvd`, `Erdos835.k16_autColoring_dvd_1785`):
   No prime square `q^2` divides `|AutColoring 16 c|` (abelian `p^2`-group orbit counting for `q ∈ {3, 5, 7}` and `17^2 ∤ 17!` via faithful embedding into `S_17`), so `|AutColoring 16 c| ∣ 3 * 5 * 7 * 17 = 1785`.
9. **7-Element Order Candidate Set at `k = 16`** (`Erdos835.k16_autColoring_card_mem`, `Erdos835.k16_autColoring_card_le_21`):
   Two Sylow-normalizer obstructions (`5 ∤ |N_G(P_7)|` and `|N_G(P_17)| = 17`) together with Sylow element-counting eliminate all 9 composite divisors `{35, 51, 85, 105, 119, 255, 357, 595, 1785}`, leaving only the 7-element candidate set:
   $$|\operatorname{AutColoring}(16, c)| \in \{1, 3, 5, 7, 15, 17, 21\}$$
   (hence `≤ 21`, down from `17! ≈ 3.56 × 10^14`; realizability of any candidate remains open).
10. **Noncommutativity at order 21** (`Erdos835.k16_autColoring_card21_nonabelian`):
    If `|AutColoring 16 c| = 21`, then `AutColoring 16 c` is non-abelian (ruling out cyclic `C_21`).
11. **Global Fixed Point Theorem** (`Erdos835.k16_autColoring_exists_global_fixed_point`):
    Every admissible 17-colouring `c` of `J(32, 16)` admits a point `x : Fin 32` fixed by every automorphism in `AutColoring 16 c`.

### Suite B — Unconditional Walsh–Hadamard Irregularity Bounds on ANY `S(15, 16, 32)` (`Walsh.lean`, `Irregularity.lean`)

Zero automorphism assumptions; holds for every single Steiner system `S(15, 16, 32)`:

1. **Shifted-indicator Walsh–Hadamard eigenfunction & interchange** (`Erdos835.walsh_bFn_eq`, `Erdos835.G_fn_interchange`, `Erdos835.G_ind_interchange`):
   For every even `k > 0` and every `S(k - 1, k, 2k)`, the **shifted indicator**
   $$b(U) = 1_B(U) - \frac{1}{k+1} 1_{\{|U|=k\}}$$
   satisfies the Walsh eigenfunction equation `W b = 2^k b` (with complement closure `bᶜ ∈ B` and `G_fn b D Z = χ_D(Z) G_fn b Z D`). Passing back to the unshifted indicator `1_B` in `G_ind_interchange` (under `D ⊆ Z`, `Even D.card`, `Z.card < k`) yields the exact identity `G_I(D, Z) - G_H(D, Z) / (k + 1)^2 = G_I(Z, D) - G_H(Z, D) / (k + 1)^2`.
2. **Universal irregularity of all 8-sets and 12-sets** (`Erdos835.s15_16_32_all_8sets_irregular`, `Erdos835.s15_16_32_all_12sets_irregular`):
   Every 8-subset (`μ_4 = 47196/5 ∉ ℤ`) and every 12-subset (`μ_6 = 4484/7 ∉ ℤ`) of ANY `S(15, 16, 32)` is irregular.
3. **Independent verification of `/submission/6ww239` mod-7 congruence** (`Erdos835.s15_16_32_casibus_mod7_congruence`):
   Mechanically verifies congruence (2) from EPAD `/submission/6ww239`.
4. **Unconditional mod-5 covering congruence** (`Erdos835.s15_16_32_mod5_congruence`, `Erdos835.s15_16_32_every_8set_covered`):
   For every 8-set `R` and every 4-subset `D ⊆ R`,
   $$\sum_{\substack{X \supseteq R \\ |X| = 10}} g_X(D) \equiv 1 \pmod{5}$$
   (coming from the integer identity `∑ g_X(D) = -10 K + 20976 ≡ 6 (mod 10) ≡ 1 (mod 5)`), forcing every 8-set `R` to lie in at least one irregular 10-set `X`.
5. **Mod-5 harmonic simple-pair obstruction and `N_10 ≥ 457,092`** (`Erdos835.simple_pairs_card_le_two`, `Erdos835.s15_16_32_irregular_10sets_ge`):
   Over `𝔽_5`, harmonicity forbids `2 K_2`, `K_3`, and `K_{1,3}` among simple pairs `P ⊆ X` (pairs with `covMult8 B (X \ P) = 1`), so each irregular 10-set contains at most 2 uniquely covered 8-sets. Let `C = C(32, 8) = 10,518,300`, `N = N_10`, `U_1` and `U_2` count 8-sets covered once and twice respectively, and `A` count irregular 10-sets having NO simple pair. Then:
   - `U_1 + 2 A ≤ 2 N` (via `simple_pairs_card_le_two`),
   - Every `R ∈ U_2` must lie in at least one irregular 10-set with NO simple pair (if both covering 10-sets `X, Y` had simple pairs `P, Q`, choosing a 4-subset `D ⊆ R \ (P ∪ Q)` would give `g_X(D) + g_Y(D) ≡ 1 + 1 = 2 ≢ 1 (mod 5)`), hence `U_2 ≤ 45 A`,
   - Incidence double-counting gives `2 C ≤ 45 N + U_1` and `3 C ≤ 45 N + 2 U_1 + U_2`.
   Eliminating `U_1, U_2, A` yields `88 C ≤ 2025 N`, proving unconditionally for EVERY `S(15, 16, 32)`:
   $$N_{10}(B) \ge \left\lceil \frac{88 \binom{32}{8}}{2025} \right\rceil = 457{,}092$$
   (strictly strengthening the first-order bound `⌈2 C(32, 8) / 47⌉ = 447,588` and closing the `N_10 = 0` loophole of `/submission/6ww239`).
6. **Combined umbrella theorems** (`Erdos835.admissible_16_combined_obstructions`, `Erdos835.property_16_combined_obstructions` in `Main.lean`):
   - `admissible_16_combined_obstructions` proves universally for EVERY admissible 17-colouring `c` that `|AutColoring 16 c| ∈ {1, 3, 5, 7, 15, 17, 21}`, `AutColoring 16 c` has a global fixed point on `Fin 32`, and every one of its 17 colour classes has at least `457,092` irregular 10-subsets.
   - `property_16_combined_obstructions` gives the corresponding existential bridge from `Property 16`.

---

## 3. Computational Cross-Checks and Bounded Searches (`experiments/`)

All C and Python scripts have self-tests (`--self-test`) and pass under `gcc -O2 -Wall -Wextra -Werror` and `python3 -O`:

| Script | Purpose & Controls | Verified Results |
|---|---|---|
| `experiments/probe_835_k16.py` | Prime-order sieve, strict-interior (`2s < k`) Walsh mean scan, `S(3, 4, 8)` numerical checks (`W b = 2^4 b`, strict `r = 1` sum, boundary `G_b` interchange on all 420 pairs). | `--self-test` (3/3) and normal execution path pass cleanly. |
| `experiments/probe_835_v2.py` | Dual-pigeonhole sieve (`k = 16`), Universal Prime-Order Gap check (`5 ≤ p ≤ 53`), `W_12 = S(5, 6, 12)` eigenfunction & boundary `G_b` interchange, `|D| = 4` mod-5 descent (`≡ 6 mod 10 ≡ 1 mod 5`, elementary bound `233,740`). | `--self-test` (3/3) and normal execution path pass cleanly. |
| `experiments/check_n10_m2.py` | `𝔽_5` harmonicity solver for 10-set simple pairs (`2K_2`, `K_{1,3}`, `K_3` infeasible; `K_{1,2}` unique with nullity 0), single-`R` local `m(R_Q) = 2` extensibility (all 4 pair types locally feasible with nullity 28; explicitly does NOT imply global compatibility), and verification of `447,588` and `457,092`. | `--self-test` (4/4) and normal execution path pass cleanly. |
| `experiments/test_z17_starters.c` | Starter-partition DLX test on `K_{p-1}` (`p = 3, 5, 7, 9, 11, 13, 17`), fast-vs-recursive count cross-check on `p = 9` (exact count 9). | `--self-test` (4/4) passes; starter-partition is UNSAT for `p = 5, 7, 11` (25 starters) and SAT for `p = 3, 13` (133 starters), `17` (3,857 starters). |
| `experiments/dlx_erdos835.c` | Kramer–Mesner DLX & `Z_p`-cyclic large-set solver; 6/6 self-test controls (`PSL(2, 11)`-`W_12` finds exact 2 solutions; `Z_5`-`LS(2,3,7)`, `Z_7`-`LS(4,5,11)`, `Z_13`-`S(4,5,15)`, `Z_17`-`S(4,5,17)` UNSAT; `Z_7`-`LS(2,3,9)` SAT). | Exhaustively enumerates all 290 `Z_19`-invariant `S(3, 4, 20)` designs (0.064s, no timeout/cap). Bounded searches (timed out, NOT exhaustive): `Z_19`-`S(4,5,21)` (50M nodes), `F_21`-`S(4,5,21)` (50M nodes), `Z_17`-`LS(2,3,19)` (5M), `Z_17`-`LS(3,4,20)` (10M), `Z_17`-`LS(4,5,21)` (5M), `Z_23`-`S(6,7,23)` (2M) — 0 solutions found within node budgets. |

---

## 4. Reproducibility Commands

With Lean `v4.34.1` and Mathlib `v4.34.1` (pinned in `lake-manifest.json`):

```bash
# 1. Build all Lean modules and verify kernel proofs
lake build Erdos835.Main Erdos835.Witnesses Erdos835

# 2. Compile and run C controls and searches
gcc -O2 -Wall -Wextra -Werror -o dlx_erdos835 experiments/dlx_erdos835.c
./dlx_erdos835 --self-test
gcc -O2 -Wall -Wextra -Werror -o test_z17_starters experiments/test_z17_starters.c
./test_z17_starters --self-test && ./test_z17_starters

# 3. Run Python self-tests and full verification scripts
python3 -O experiments/check_n10_m2.py --self-test && python3 -O experiments/check_n10_m2.py
python3 -O experiments/probe_835_k16.py --self-test && python3 -O experiments/probe_835_k16.py
python3 -O experiments/probe_835_v2.py --self-test && python3 -O experiments/probe_835_v2.py
```

---

## 5. Module Inventory

| File | Role |
|---|---|
| `Erdos835.lean` | Root library import (`Erdos835.Main`, `Erdos835.Witnesses`) |
| `Erdos835/Defs.lean` | `Property`, `IsAdmissible`, `IsSteiner`, `AutSteiner`, `AutColoring`, `ColorFixingSubgroup`, `colorPermHom`, replication numbers, Lucas subdesign obstruction |
| `Erdos835/Witnesses.lean` | Pure-kernel non-vacuity witnesses (`property_two`, `steiner_1_2_4_exists`) |
| `Erdos835/Walsh.lean` | Walsh–Hadamard transform, involution, shifted-indicator eigenfunction `W b = 2^k b`, complement closure, `G_fn_interchange` |
| `Erdos835/Irregularity.lean` | Universal 8-set/12-set irregularity, independent verification of `/submission/6ww239` mod-7 congruence, mod-5 covering congruence (`≡ 1 mod 5`), harmonic simple-pair obstruction (`≤ 2`), second-order bound `N_10 ≥ 457,092` |
| `Erdos835/Automorphisms.lean` | Cycle decomposition, colour-fixing rigidity, prime cutoff `q > k + 1`, Universal Prime-Order Gap, shift-and-reflection dihedral obstruction, involution exclusion for all `4 ∣ k`, faithful `S_{2^m + 1}` embedding |
| `Erdos835/Classification16.lean` | `k = 16` prime exclusions, unique cycle types, squarefreeness (`∣ 1785`), Sylow-normalizer obstructions (`5 ∤ |N(P_7)|`, `|N(P_17)| = 17`), 7-element order candidate set `{1, 3, 5, 7, 15, 17, 21}`, noncommutativity at 21, Global Fixed Point Theorem |
| `Erdos835/Main.lean` | Umbrella re-export, universal `admissible_16_combined_obstructions`, and existential `property_16_combined_obstructions` |
