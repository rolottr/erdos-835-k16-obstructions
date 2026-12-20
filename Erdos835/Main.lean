import Erdos835.Defs
import Erdos835.Walsh
import Erdos835.Irregularity
import Erdos835.Automorphisms
import Erdos835.Classification16

/-!
# Erdős Problem 835 — Pure-Kernel Lean 4 Obstructions (`k = 16` and Prime `p = k + 1`)

This umbrella module re-exports the pure-kernel Lean 4 formalization (no `sorry`, no `admit`,
no `native_decide`, standard axioms only) studying the smallest open case `k = 16`
(`J(32, 16)`, 17-colourings / large sets `LS(15, 16, 32)` of 17 disjoint Steiner systems
`S(15, 16, 32)`) and general prime `p = k + 1` cases of Erdős Problem #835.

## Headline Theorems

### Suite A — Universal & `k = 16` Automorphism Group Obstructions
- `colorFixing_prime_order_dvd_and_fpf`: prime-order colour-fixing automorphisms have `q ∣ k` and are fpf.
- `autColoring_no_prime_gt_succ`: for all `k ≥ 1`, no prime `q > k + 1` divides `|AutColoring k c|`
  (at `k = 16`: rules out `q ∈ {19, 23, 29, 31}`, ruling out cyclic `Z_31 + 1`, `AGL(1, 31)`, `PGL(2, 31)`).
- `autSteiner_universal_prime_gap` & `autColoring_universal_prime_gap`: for every odd prime
  `p = k + 1 ≥ 5`, no prime `q ∈ (2k/3, k+1] \ {k-1}` divides `|AutSteiner B|` (sharp at `W_12`);
  at `k = 16`, rules out `11, 13` for both `S` and `LS`, and `17` for `S`.
- `autSteiner_no_dihedral`: for every even `k ≥ 4`, no single `S(k - 1, k, 2 * k)` admits the
  shift-and-reflection dihedral action of `D_{2k - 1}` on `0 .. 2 * k - 2` fixing `2 * k - 1`.
- `autColoring_odd_order_of_four_dvd`: pure-kernel Lean 4 proof that `|AutColoring k c|` is odd
  for ALL `4 ∣ k` (`k ≥ 4`).
- `colorPermHom_injective_of_pow_two`: faithful embedding `AutColoring (2^m) c ↪ S_{2^m + 1}` for all `m ≥ 2`.
- `k16_autColoring_card_mem`: **7-Element Order Candidate Set**:
  `|AutColoring 16 c| ∈ {1, 3, 5, 7, 15, 17, 21}` (hence `≤ 21`).
- `k16_autColoring_card21_nonabelian`: if `|AutColoring 16 c| = 21`, the group is non-abelian
  (ruling out cyclic `C_21`).
- `k16_autColoring_exists_global_fixed_point`: EVERY admissible 17-colouring of `J(32, 16)` has a
  point of `Fin 32` fixed by ALL automorphisms in `AutColoring 16 c`.

### Suite B — Unconditional Walsh–Hadamard Irregularity Bounds on ANY `S(15, 16, 32)`
- `walsh_bFn_eq` & `G_fn_interchange`: Walsh–Hadamard eigenfunction (`W b = 2^k b` for the shifted
  indicator `b(U) = 1_B(U) - (1 / (k + 1)) * 1_{|U| = k}`) and bilinear interchange theorem
  for all even `k > 0` (`G_ind_interchange` includes the `G_H / (k + 1)^2` correction for
  `D ⊆ Z`, even `|D|`, `|Z| < k`).
- `s15_16_32_all_8sets_irregular` & `s15_16_32_all_12sets_irregular`: EVERY 8-set and EVERY 12-set
  of any `S(15, 16, 32)` is irregular (`μ_4 = 47196/5 ∉ ℤ`, `μ_6 = 4484/7 ∉ ℤ`).
- `s15_16_32_mod5_congruence` & `s15_16_32_every_8set_covered`: unconditional mod-5 covering
  congruence (`∑ g_X(D) ≡ 1 [ZMOD 5]`) forcing every 8-set to lie in `≥ 1` irregular 10-set.
- `s15_16_32_irregular_10sets_ge`: **Unconditional lower bound on `N_10` alone**:
  every `S(15, 16, 32)` has at least `457,092` irregular 10-subsets (`N_10 ≥ 457,092`),
  closing the `N_10 = 0` gap left open by the combined `(N_14, N_10)` inequality of `/submission/6ww239`.
- `s15_16_32_casibus_mod7_congruence`: independent pure-kernel Lean 4 proof of the mod-7 congruence
  from EPAD `/submission/6ww239`.
-/

namespace Erdos835

/-- Universally quantified umbrella theorem: EVERY admissible 17-colouring `c` of `J(32, 16)`
satisfies the 7-element automorphism order restriction `|AutColoring 16 c| ∈ {1, 3, 5, 7, 15, 17, 21}`,
fixes a global point on `Fin 32`, and has at least `457,092` irregular 10-subsets in EVERY one of
its 17 colour classes. -/
theorem admissible_16_combined_obstructions {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c) :
    Fintype.card (AutColoring 16 c) ∈ ({1, 3, 5, 7, 15, 17, 21} : Finset ℕ) ∧
      (∃ x : Fin 32, ∀ g : AutColoring 16 c, g.1 x = x) ∧
      (∀ i : Fin 17, 457092 ≤ (irreg10Sets (colorClass 16 c i)).card) :=
  ⟨k16_autColoring_card_mem hc, k16_autColoring_exists_global_fixed_point hc, fun i =>
    s15_16_32_irregular_10sets_ge (colorClass_isSteiner (by decide) hc i)⟩

/-- Existential bridge from `Property 16`: any witness `c` to `Property 16` simultaneously
satisfies the 7-element automorphism order restriction, has a global fixed point on `Fin 32`,
and has at least `457,092` irregular 10-subsets in each of its 17 colour classes. -/
theorem property_16_combined_obstructions (h : Property 16) :
    ∃ c : KSub 32 16 → Fin 17, IsAdmissible 16 c ∧
      Fintype.card (AutColoring 16 c) ∈ ({1, 3, 5, 7, 15, 17, 21} : Finset ℕ) ∧
      (∃ x : Fin 32, ∀ g : AutColoring 16 c, g.1 x = x) ∧
      (∀ i : Fin 17, 457092 ≤ (irreg10Sets (colorClass 16 c i)).card) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc, admissible_16_combined_obstructions hc⟩

end Erdos835
