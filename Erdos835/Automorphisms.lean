import Erdos835.Walsh
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Erdős Problem 835: Universal Automorphism Group Obstructions

Proves (for ALL `k` in the stated families, pure-kernel Lean 4):
1. **Colour-Preserving Subgroup Theorem (`colorFixing_prime_order_dvd_and_fpf`)**:
   Every prime-order element `g` preserving all colour classes of `LS(k - 1, k, 2 * k)`
   satisfies `q ∣ k` and has zero fixed points.
2. **Universal Large-Prime Exclusion (`autColoring_no_prime_gt_succ`)**:
   For every `k ≥ 1`, no prime `q > k + 1` divides `|AutColoring k c|` (at `k = 16`: rules out
   `q = 19, 23, 29, 31` unconditionally with zero search!).
3. **Universal Fixed-Point Subdesign Lemma (`autSteiner_fix_card_le_or_eq`) & `autSteiner_no_order_succ`**:
   For every `S(k - 1, k, 2 * k)` (`k ≥ 2`) and `g ≠ 1` in `AutSteiner B`, either `|Fix g| ≤ k - 2`
   or `|Fix g| = k` and `Fix g ∈ B`. In particular `(k + 1) ∤ |AutSteiner B|` when `k + 1` is prime.
4. **Universal Prime-Order Gap Theorem (`autSteiner_universal_prime_gap`, `autColoring_universal_prime_gap`)**:
   For every odd prime `p = k + 1 ≥ 5` and every prime `q ∈ (2k/3, k+1] \ {k-1}`,
   `q ∤ |AutSteiner B|` (and for `q ≠ k + 1`, `q ∤ |AutColoring k c|`). Sharp at `q = k - 1` (`W_12`).
   At `k = 16`: rules out `q = 11, 13` for both `S(15, 16, 32)` and `LS(15, 16, 32)`, and `q = 17` for `S(15, 16, 32)`.
5. **Universal Dihedral Action Obstruction (`autSteiner_no_dihedral`)**:
   For every even `k ≥ 4`, no single `S(k - 1, k, 2 * k)` admits the shift-and-reflection action
   of `D_{2k - 1}` on `0 .. 2 * k - 2` fixing `2 * k - 1`
   (at `k = 16`: rules out the standard point-fixing `D_31` action, and hence standard `AGL(1, 31)`
   and `PGL(2, 31)` actions, even for a single `S(15, 16, 32)`).
6. **General Conjugacy Lemma (`conjugacy_fix_card`)** on `g`-invariant `(k - 1)`-sets.
7. **Involution Exclusion for ALL `4 ∣ k` (`autColoring_odd_order_of_four_dvd`)**:
   Pure-kernel Lean 4 proof that `|AutColoring k c|` is odd whenever `4 ∣ k` (`k ≥ 4`).
8. **Faithful Colour Embedding for ALL `k = 2^m ≥ 4` (`colorPermHom_injective_of_pow_two`)**:
   `ColorFixingSubgroup k c = ⊥`, so `AutColoring k c ↪ Equiv.Perm (Fin (k + 1))`.
-/

open Finset
open scoped Nat

namespace Erdos835

section PrimeOrderOrbits

/-- Fixed-point set of a permutation `g` on `Fin n`. -/
def fixFinset {n : ℕ} (g : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => g x = x

/-- Orbit of `x` under powers `0 .. q - 1` of `g`. -/
def orbitSet {n : ℕ} (g : Equiv.Perm (Fin n)) (q : ℕ) (x : Fin n) : Finset (Fin n) :=
  (range q).image fun i => (g ^ i) x

/-- Set of nontrivial `q`-orbits of `g`. -/
def cycleOrbits {n : ℕ} (g : Equiv.Perm (Fin n)) (q : ℕ) : Finset (Finset (Fin n)) :=
  (univ.filter fun x => g x ≠ x).image (orbitSet g q)

lemma mem_fixFinset {n : ℕ} {g : Equiv.Perm (Fin n)} {x : Fin n} :
    x ∈ fixFinset g ↔ g x = x := by
  simp [fixFinset]

/-- Modular multiplicative inverse mod a prime `q`: for `0 < d < q`, `∃ u, (d * u) % q = 1`. -/
lemma exists_mul_emod_eq_one_of_prime {q d : ℕ} (hq : Nat.Prime q) (hd0 : 0 < d) (hdlt : d < q) :
    ∃ u : ℕ, (d * u) % q = 1 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hdne : (d : ZMod q) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff d q).mp h
    exact Nat.not_dvd_of_pos_of_lt hd0 hdlt hdvd
  refine ⟨((d : ZMod q)⁻¹).val, ?_⟩
  have hmul : ((d * ((d : ZMod q)⁻¹).val : ℕ) : ZMod q) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hdne]
  have hval := congrArg ZMod.val hmul
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact hval

lemma orbitSet_pow_eq_self {n q : ℕ} {g : Equiv.Perm (Fin n)} (hq : Nat.Prime q) (hord : orderOf g = q)
    {x : Fin n} (hmove : g x ≠ x) {i j : ℕ} (hi : i < q) (hj : j < q)
    (heq : (g ^ i) x = (g ^ j) x) : i = j := by
  have hgq : g ^ q = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hd_pos : 0 < j - i := by omega
  have hd_lt : j - i < q := by omega
  set d := j - i
  have hgd : (g ^ d) x = x := by
    have h1 : g ^ j = g ^ i * g ^ d := by rw [← pow_add, show i + d = j by omega]
    rw [h1, Equiv.Perm.mul_apply] at heq
    exact (g ^ i).injective heq.symm
  obtain ⟨u, hu⟩ := exists_mul_emod_eq_one_of_prime hq hd_pos hd_lt
  have hpow_fix : ∀ m : ℕ, (g ^ (d * m)) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hgd, ih]
  have h1 : (g ^ (d * u)) x = x := hpow_fix u
  have hdiv : d * u = q * (d * u / q) + (d * u) % q := (Nat.div_add_mod (d * u) q).symm
  rw [hu] at hdiv
  have hgpow : g ^ (d * u) = g := by
    rw [hdiv, pow_add, pow_mul, hgq, one_pow, one_mul, pow_one]
  rw [hgpow] at h1
  exact hmove h1

lemma orbitSet_card_eq {n q : ℕ} {g : Equiv.Perm (Fin n)} (hq : Nat.Prime q) (hord : orderOf g = q)
    {x : Fin n} (hmove : g x ≠ x) : (orbitSet g q x).card = q := by
  unfold orbitSet
  rw [card_image_of_injOn, card_range]
  intro i hi j hj heq
  exact orbitSet_pow_eq_self hq hord hmove (mem_range.mp (mem_coe.mp hi))
    (mem_range.mp (mem_coe.mp hj)) heq

lemma orbitSet_map_eq {n q : ℕ} {g : Equiv.Perm (Fin n)} (hord : orderOf g = q) (hqpos : 0 < q)
    (x : Fin n) : (orbitSet g q x).map g.toEmbedding = orbitSet g q x := by
  have hgq : g ^ q = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  ext y
  simp only [orbitSet, mem_map, mem_image, mem_range, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    by_cases hlast : i + 1 < q
    · refine ⟨i + 1, hlast, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
    · have hiq : i + 1 = q := by omega
      refine ⟨0, hqpos, ?_⟩
      have : g ((g ^ i) x) = (g ^ (i + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [this, hiq, hgq]; simp
  · rintro ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨(g ^ (q - 1)) x, ⟨q - 1, by omega, rfl⟩, ?_⟩
      have : g ((g ^ (q - 1)) x) = (g ^ q) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show q - 1 + 1 = q by omega]
      rw [this, hgq]; simp
    · refine ⟨(g ^ (i - 1)) x, ⟨i - 1, by omega, rfl⟩, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show i - 1 + 1 = i by omega]

lemma orbitSet_eq_of_mem {n q : ℕ} {g : Equiv.Perm (Fin n)} (hord : orderOf g = q) (hqpos : 0 < q)
    {x y : Fin n} (hy : y ∈ orbitSet g q x) : orbitSet g q y = orbitSet g q x := by
  have hgq : g ^ q = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  simp only [orbitSet, mem_image, mem_range] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  ext z
  simp only [orbitSet, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + k) % q, Nat.mod_lt _ hqpos, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hdiv : j + k = q * ((j + k) / q) + (j + k) % q := (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hgq, one_pow, one_mul]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + q - k) % q, Nat.mod_lt _ hqpos, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hadd : ((j + q - k) % q + k) % q = j := by
      have : (j + q - k) + k = j + q := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hdiv : (j + q - k) % q + k = q * (((j + q - k) % q + k) / q) + ((j + q - k) % q + k) % q :=
      (Nat.div_add_mod _ _).symm
    rw [hdiv, hadd, pow_add, pow_mul, hgq, one_pow, one_mul]

lemma cycleOrbits_pairwiseDisjoint {n q : ℕ} {g : Equiv.Perm (Fin n)} (hord : orderOf g = q)
    (hqpos : 0 < q) : (cycleOrbits g q : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [cycleOrbits, mem_coe, mem_image, mem_filter, mem_univ, true_and] at hC₁ hC₂
  obtain ⟨x, _, rfl⟩ := hC₁
  obtain ⟨y, _, rfl⟩ := hC₂
  rw [Function.onFun, id, disjoint_left]
  intro z hz1 hz2
  have heq : orbitSet g q x = orbitSet g q y :=
    (orbitSet_eq_of_mem hord hqpos hz1).symm.trans (orbitSet_eq_of_mem hord hqpos hz2)
  exact hne heq

lemma cycleOrbits_biUnion_eq {n q : ℕ} {g : Equiv.Perm (Fin n)} (hord : orderOf g = q)
    (hqpos : 0 < q) : (cycleOrbits g q).biUnion id = univ \ fixFinset g := by
  ext y
  simp only [mem_biUnion, cycleOrbits, mem_image, mem_filter, mem_univ, true_and, id,
    mem_sdiff, fixFinset]
  constructor
  · rintro ⟨_, ⟨x, hmove, rfl⟩, hy⟩
    intro hfix
    have hsame := orbitSet_eq_of_mem hord hqpos hy
    have hx_in : x ∈ orbitSet g q y := by
      rw [hsame]; exact mem_image.mpr ⟨0, mem_range.mpr hqpos, by simp⟩
    simp only [orbitSet, mem_image, mem_range] at hx_in
    obtain ⟨i, _, rfl⟩ := hx_in
    have hpow : ∀ m : ℕ, (g ^ m) y = y := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    rw [hpow i] at hmove
    exact hmove hfix
  · intro hmove
    exact ⟨orbitSet g q y, ⟨y, hmove, rfl⟩, mem_image.mpr ⟨0, mem_range.mpr hqpos, by simp⟩⟩

/-- Orbit-counting identity for a prime-order permutation `g` on `Fin n`:
`(cycleOrbits g q).card * q + (fixFinset g).card = n`. -/
theorem prime_order_cycle_decomp {n q : ℕ} {g : Equiv.Perm (Fin n)}
    (hq : Nat.Prime q) (hord : orderOf g = q) :
    (cycleOrbits g q).card * q + (fixFinset g).card = n := by
  have hdisj := cycleOrbits_pairwiseDisjoint hord hq.pos
  have hcard_bi : ((cycleOrbits g q).biUnion id).card = (cycleOrbits g q).card * q := by
    rw [card_biUnion hdisj]
    have hpt : ∀ C ∈ cycleOrbits g q, C.card = q := by
      intro C hC
      simp only [cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at hC
      obtain ⟨x, hmove, rfl⟩ := hC
      exact orbitSet_card_eq hq hord hmove
    simp only [id]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
  rw [cycleOrbits_biUnion_eq hord hq.pos, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin] at hcard_bi
  have hfle : (fixFinset g).card ≤ n := by
    simpa [Fintype.card_fin] using card_le_univ (fixFinset g)
  omega

/-- Every `g`-invariant subset `U` (of a prime-order permutation `g`) decomposes as a union of
`a` full `q`-cycles and `b` fixed points, so `U.card = a * q + b` with `a ≤ c` and `b ≤ f`. -/
lemma inv_subset_decomp {n q : ℕ} {g : Equiv.Perm (Fin n)} (hq : Nat.Prime q) (hord : orderOf g = q)
    {U : Finset (Fin n)} (hU : U.map g.toEmbedding = U) :
    ∃ (A : Finset (Finset (Fin n))) (F₀ : Finset (Fin n)),
      A ⊆ cycleOrbits g q ∧ F₀ ⊆ fixFinset g ∧
      U = A.biUnion id ∪ F₀ ∧ U.card = A.card * q + F₀.card := by
  let A := (cycleOrbits g q).filter (· ⊆ U)
  let F₀ := U ∩ fixFinset g
  have hAsub : A ⊆ cycleOrbits g q := filter_subset _ _
  have hFsub : F₀ ⊆ fixFinset g := inter_subset_right
  have hmem_inv : ∀ x ∈ U, g x ∈ U := fun x hx => by
    rw [← hU]; exact mem_map.mpr ⟨x, hx, rfl⟩
  have hpow_inv : ∀ m x, x ∈ U → (g ^ m) x ∈ U := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih => intro x hx; rw [pow_succ', Equiv.Perm.mul_apply]; exact hmem_inv _ (ih x hx)
  have hUeq : U = A.biUnion id ∪ F₀ := by
    ext x
    simp only [A, F₀, mem_union, mem_biUnion, mem_filter, mem_inter, id]
    constructor
    · intro hxU
      by_cases hfix : x ∈ fixFinset g
      · exact Or.inr ⟨hxU, hfix⟩
      · left
        have hmove : g x ≠ x := fun h => hfix (mem_fixFinset.mpr h)
        refine ⟨orbitSet g q x, ⟨mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hmove⟩, rfl⟩, ?_⟩,
          mem_image.mpr ⟨0, mem_range.mpr hq.pos, by simp⟩⟩
        intro y hy
        simp only [orbitSet, mem_image, mem_range] at hy
        obtain ⟨i, _, rfl⟩ := hy
        exact hpow_inv i x hxU
    · rintro (⟨C, ⟨_, hCU⟩, hxC⟩ | ⟨hxU, _⟩)
      · exact hCU hxC
      · exact hxU
  have hdisj : Disjoint (A.biUnion id) F₀ := by
    rw [disjoint_left]
    intro x hxA hxF
    have h1 : x ∈ (cycleOrbits g q).biUnion id := by
      simp only [mem_biUnion, id] at hxA ⊢
      obtain ⟨C, hC, hxC⟩ := hxA
      exact ⟨C, hAsub hC, hxC⟩
    rw [cycleOrbits_biUnion_eq hord hq.pos, mem_sdiff] at h1
    exact h1.2 (hFsub hxF)
  have hcard : U.card = A.card * q + F₀.card := by
    rw [hUeq, card_union_of_disjoint hdisj,
        card_biUnion ((cycleOrbits_pairwiseDisjoint hord hq.pos).subset hAsub)]
    congr 1
    have hpt : ∀ C ∈ A, C.card = q := by
      intro C hC
      have hC' := hAsub hC
      simp only [cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at hC'
      obtain ⟨x, hmove, rfl⟩ := hC'
      exact orbitSet_card_eq hq hord hmove
    simp only [id]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
  exact ⟨A, F₀, hAsub, hFsub, hUeq, hcard⟩

/-- Existence of a `g`-invariant subset made of `a` chosen `q`-cycles from `S ⊆ cycleOrbits g q`
and `b` fixed points from `fixFinset g`. -/
lemma exists_inv_subset_from {n q : ℕ} {g : Equiv.Perm (Fin n)} (hq : Nat.Prime q)
    (hord : orderOf g = q) {S : Finset (Finset (Fin n))} (hS : S ⊆ cycleOrbits g q)
    {a b : ℕ} (ha : a ≤ S.card) (hb : b ≤ (fixFinset g).card) :
    ∃ U : Finset (Fin n), U ⊆ S.biUnion id ∪ fixFinset g ∧
      U.map g.toEmbedding = U ∧ U.card = a * q + b ∧
      (U ∩ fixFinset g).card = b := by
  obtain ⟨A, hAS, hAc⟩ := exists_subset_card_eq ha
  obtain ⟨F₀, hF₀, hFc⟩ := exists_subset_card_eq hb
  let U := A.biUnion id ∪ F₀
  have hdisj : Disjoint (A.biUnion id) F₀ := by
    rw [disjoint_left]
    intro x hxA hxF
    have h1 : x ∈ (cycleOrbits g q).biUnion id := by
      simp only [mem_biUnion, id] at hxA ⊢
      obtain ⟨C, hC, hxC⟩ := hxA
      exact ⟨C, hS (hAS hC), hxC⟩
    rw [cycleOrbits_biUnion_eq hord hq.pos, mem_sdiff] at h1
    exact h1.2 (hF₀ hxF)
  have hsub : U ⊆ S.biUnion id ∪ fixFinset g := by
    refine union_subset_union ?_ hF₀
    intro x hx
    simp only [mem_biUnion, id] at hx ⊢
    obtain ⟨C, hC, hxC⟩ := hx
    exact ⟨C, hAS hC, hxC⟩
  have hmap : U.map g.toEmbedding = U := by
    ext y
    simp only [U, mem_map, mem_union, mem_biUnion, id, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, (⟨C, hCA, hxC⟩ | hxF), rfl⟩
      · left
        have hC' := hS (hAS hCA)
        simp only [cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at hC'
        obtain ⟨z, _, rfl⟩ := hC'
        refine ⟨orbitSet g q z, hCA, ?_⟩
        rw [← orbitSet_map_eq hord hq.pos z]
        exact mem_map.mpr ⟨x, hxC, rfl⟩
      · right
        rw [mem_fixFinset.mp (hF₀ hxF)]
        exact hxF
    · rintro (⟨C, hCA, hyC⟩ | hyF)
      · have hC' := hS (hAS hCA)
        simp only [cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at hC'
        obtain ⟨z, _, rfl⟩ := hC'
        rw [← orbitSet_map_eq hord hq.pos z] at hyC
        obtain ⟨x, hxC, rfl⟩ := mem_map.mp hyC
        exact ⟨x, Or.inl ⟨orbitSet g q z, hCA, hxC⟩, rfl⟩
      · exact ⟨y, Or.inr hyF, mem_fixFinset.mp (hF₀ hyF)⟩
  have hcard : U.card = a * q + b := by
    rw [card_union_of_disjoint hdisj,
        card_biUnion ((cycleOrbits_pairwiseDisjoint hord hq.pos).subset (hAS.trans hS)), hFc]
    congr 1
    have hpt : ∀ C ∈ A, C.card = q := by
      intro C hC
      have hC' := hS (hAS hC)
      simp only [cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at hC'
      obtain ⟨x, hmove, rfl⟩ := hC'
      exact orbitSet_card_eq hq hord hmove
    simp only [id]
    rw [sum_congr rfl hpt, sum_const, hAc, smul_eq_mul]
  have hcap : U ∩ fixFinset g = F₀ := by
    ext x
    simp only [U, mem_inter, mem_union]
    constructor
    · rintro ⟨hA | hF, hfix⟩
      · exfalso
        have h1 : x ∈ (cycleOrbits g q).biUnion id := by
          simp only [mem_biUnion, id] at hA ⊢
          obtain ⟨C, hC, hxC⟩ := hA
          exact ⟨C, hS (hAS hC), hxC⟩
        rw [cycleOrbits_biUnion_eq hord hq.pos, mem_sdiff] at h1
        exact h1.2 hfix
      · exact hF
    · intro hF; exact ⟨Or.inr hF, hF₀ hF⟩
  exact ⟨U, hsub, hmap, hcard, by rw [hcap, hFc]⟩

end PrimeOrderOrbits

section ColorFixingAndLargePrimes

/-- Arithmetic decomposition helper for `colorFixing_prime_order_dvd_and_fpf`:
if `c_cnt * q + f = 2 * k`, `1 ≤ c_cnt`, `2 ≤ q`, `0 < k`, and `¬(q ∣ k) ∨ 0 < f`,
then there exist `a ≤ c_cnt - 1`, `b ≤ f`, `1 ≤ r ≤ q - 1` with `a * q + b + r = k`. -/
private lemma exists_arc_decomp {k q c_cnt f : ℕ} (hk : 0 < k) (hq2 : 2 ≤ q)
    (hdecomp : c_cnt * q + f = 2 * k) (hc_pos : 1 ≤ c_cnt)
    (hcases : ¬ (q ∣ k) ∨ 0 < f) :
    ∃ a b r : ℕ, a ≤ c_cnt - 1 ∧ b ≤ f ∧ 1 ≤ r ∧ r ≤ q - 1 ∧ a * q + b + r = k := by
  have hqpos : 0 < q := by omega
  set Q := k / q
  set R := k % q
  have hkQR : Q * q + R = k := by rw [mul_comm]; exact Nat.div_add_mod k q
  have hRlt : R < q := Nat.mod_lt k hqpos
  rcases hcases with hndvd | hfpos
  · have hRpos : 1 ≤ R := by
      have : R ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    by_cases hQ : Q ≤ c_cnt - 1
    · exact ⟨Q, 0, R, hQ, Nat.zero_le f, hRpos, by omega, by omega⟩
    · have hcle : c_cnt ≤ Q := by omega
      have hQpos : 1 ≤ Q := by omega
      refine ⟨c_cnt - 1, (Q - (c_cnt - 1)) * q, R, le_rfl, ?_, hRpos, by omega, ?_⟩
      · have : (Q - (c_cnt - 1)) * q + c_cnt * q = (Q + 1) * q := by
          have : (Q - (c_cnt - 1)) + c_cnt = Q + 1 := by omega
          nlinarith
        nlinarith
      · have : (c_cnt - 1) + (Q - (c_cnt - 1)) = Q := by omega
        nlinarith
  · by_cases hR0 : R = 0
    · have hQpos : 1 ≤ Q := by
        by_cases hQ0 : Q = 0
        · rw [hQ0, zero_mul, hR0, add_zero] at hkQR; omega
        · exact Nat.pos_of_ne_zero hQ0
      by_cases hQ : Q - 1 ≤ c_cnt - 1
      · refine ⟨Q - 1, 1, q - 1, hQ, hfpos, by omega, le_rfl, ?_⟩
        have : (Q - 1) * q + q = Q * q := by
          have : (Q - 1) + 1 = Q := by omega
          nlinarith
        omega
      · have hcle : c_cnt ≤ Q - 1 := by omega
        refine ⟨c_cnt - 1, (Q - c_cnt) * q + 1, q - 1, le_rfl, ?_, by omega, le_rfl, ?_⟩
        · have : (Q - c_cnt) * q + c_cnt * q = Q * q := by
            have : (Q - c_cnt) + c_cnt = Q := by omega
            nlinarith
          nlinarith
        · have : (c_cnt - 1) * q + (Q - c_cnt) * q + q = Q * q := by
            have : (c_cnt - 1) + (Q - c_cnt) + 1 = Q := by omega
            nlinarith
          omega
    · have hRpos : 1 ≤ R := by omega
      by_cases hQ : Q ≤ c_cnt - 1
      · exact ⟨Q, 0, R, hQ, Nat.zero_le f, hRpos, by omega, by omega⟩
      · have hcle : c_cnt ≤ Q := by omega
        have hQpos : 1 ≤ Q := by omega
        refine ⟨c_cnt - 1, (Q - (c_cnt - 1)) * q, R, le_rfl, ?_, hRpos, by omega, ?_⟩
        · have : (Q - (c_cnt - 1)) * q + c_cnt * q = (Q + 1) * q := by
            have : (Q - (c_cnt - 1)) + c_cnt = Q + 1 := by omega
            nlinarith
          nlinarith
        · have : (c_cnt - 1) + (Q - (c_cnt - 1)) = Q := by omega
          nlinarith

/-- **Universal Colour-Preserving Subgroup Theorem**:
Every prime-order element `g ∈ ColorFixingSubgroup k c` (`k ≥ 1`) satisfies `q ∣ k` AND
is fixed-point-free (`(fixFinset g).card = 0`). -/
theorem colorFixing_prime_order_dvd_and_fpf {k q : ℕ} (hk : 0 < k)
    {c : KSub (2 * k) k → Fin (k + 1)} (hc : IsAdmissible k c)
    {g : Equiv.Perm (Fin (2 * k))} (hg : g ∈ ColorFixingSubgroup k c)
    (hq : Nat.Prime q) (hord : orderOf g = q) :
    q ∣ k ∧ (fixFinset g).card = 0 := by
  have hdecomp := prime_order_cycle_decomp hq hord
  set c_cnt := (cycleOrbits g q).card
  set f := (fixFinset g).card
  have hc_pos : 1 ≤ c_cnt := by
    by_contra h0
    have hc0 : c_cnt = 0 := by omega
    have hf : f = 2 * k := by rw [hc0, zero_mul, zero_add] at hdecomp; exact hdecomp
    have hfix_all : fixFinset g = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hf)
    have hg1 : g = 1 := Equiv.ext fun x =>
      mem_fixFinset.mp (by rw [hfix_all]; exact mem_univ x)
    rw [hg1, orderOf_one] at hord
    exact absurd hord.symm hq.ne_one
  by_contra hbad
  have hcases : ¬ (q ∣ k) ∨ 0 < f := by
    by_contra hneg; push Not at hneg; exact hbad ⟨hneg.1, by omega⟩
  obtain ⟨a, b, r, ha, hb, hr1, hr2, habr_eq⟩ :=
    exists_arc_decomp hk hq.two_le hdecomp hc_pos hcases
  -- Pick one q-cycle C₁ = orbitSet g q x₀ (g x₀ ≠ x₀), build g-invariant U disjoint from C₁ of card a*q + b,
  -- and take B = U ∪ arc(x₀, r) so |B| = k, g(B) ≠ B, |B ∩ g(B)| = k - 1!
  obtain ⟨C₁, hC₁⟩ := card_pos.mp (by omega : 0 < (cycleOrbits g q).card)
  have hC₁' := hC₁
  simp only [cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at hC₁'
  obtain ⟨x₀, hx₀_move, hC₁_eq⟩ := hC₁'
  let S := (cycleOrbits g q).erase C₁
  have hScard : S.card = c_cnt - 1 := card_erase_of_mem hC₁
  have haS : a ≤ ((cycleOrbits g q).erase C₁).card := by rw [← hScard] at ha; exact ha
  obtain ⟨U, hUsub, hUmap, hUcard, -⟩ :=
    exists_inv_subset_from hq hord (erase_subset C₁ (cycleOrbits g q)) haS hb
  let arc : Finset (Fin (2 * k)) := (range r).image fun i => (g ^ i) x₀
  have harc_sub : arc ⊆ C₁ := by
    rw [← hC₁_eq]
    intro y hy
    simp only [arc, orbitSet, mem_image, mem_range] at hy ⊢
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨i, by omega, rfl⟩
  have hdisj_UC₁ : Disjoint U C₁ := by
    rw [disjoint_left]
    intro y hyU hyC₁
    have h1 := hUsub hyU
    simp only [mem_union, mem_biUnion, id, mem_erase] at h1
    rcases h1 with ⟨C₂, ⟨hC₂ne, hC₂mem⟩, hyC₂⟩ | hyF
    · exact disjoint_left.mp (cycleOrbits_pairwiseDisjoint hord hq.pos hC₂mem hC₁ hC₂ne) hyC₂ hyC₁
    · have h2 : y ∈ (cycleOrbits g q).biUnion id := mem_biUnion.mpr ⟨C₁, hC₁, hyC₁⟩
      rw [cycleOrbits_biUnion_eq hord hq.pos, mem_sdiff] at h2
      exact h2.2 hyF
  have hdisj_Uarc : Disjoint U arc := hdisj_UC₁.mono_right harc_sub
  have harc_card : arc.card = r := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj heq
    exact orbitSet_pow_eq_self hq hord hx₀_move (by have := mem_range.mp (mem_coe.mp hi); omega)
      (by have := mem_range.mp (mem_coe.mp hj); omega) heq
  let B : Finset (Fin (2 * k)) := U ∪ arc
  have hBcard : B.card = k := by rw [card_union_of_disjoint hdisj_Uarc, hUcard, harc_card, habr_eq]
  let s : KSub (2 * k) k := ⟨B, hBcard⟩
  let gs : KSub (2 * k) k := permActKSub g s
  have harc_map : arc.map g.toEmbedding = (Ico 1 (r + 1)).image (fun i => (g ^ i) x₀) := by
    ext y
    simp only [arc, mem_map, mem_image, mem_range, mem_Ico, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i + 1, ⟨by omega, by omega⟩, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact ⟨(g ^ (i - 1)) x₀, ⟨i - 1, by omega, rfl⟩,
        by rw [← Equiv.Perm.mul_apply, ← pow_succ', show i - 1 + 1 = i by omega]⟩
  have hgs_val : gs.val = U ∪ arc.map g.toEmbedding := by
    simp only [gs, permActKSub_val, s, B, map_union, hUmap]
  have hx₀_not_map : x₀ ∉ arc.map g.toEmbedding := by
    rw [harc_map, mem_image]
    rintro ⟨i, hi, heq⟩
    simp only [mem_Ico] at hi
    have h0 := orbitSet_pow_eq_self hq hord hx₀_move (i := i) (j := 0) (by omega) hq.pos
      (by simpa using heq)
    omega
  have hsne : s ≠ gs := by
    intro h
    have hx₀_in_B : x₀ ∈ s.val := mem_union_right U (mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩)
    rw [h, hgs_val, mem_union] at hx₀_in_B
    rcases hx₀_in_B with hx₀U | hx₀m
    · exact disjoint_left.mp hdisj_Uarc hx₀U (mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩)
    · exact hx₀_not_map hx₀m
  have hrq : r < q := by omega
  have hinter_eq : s.val ∩ gs.val = U ∪ (Ico 1 r).image (fun i => (g ^ i) x₀) := by
    rw [hgs_val]
    change (U ∪ arc) ∩ (U ∪ arc.map g.toEmbedding) = U ∪ (Ico 1 r).image (fun i => (g ^ i) x₀)
    ext y
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hyU | hyA, hyU' | hyM⟩
      · exact Or.inl hyU
      · exact Or.inl hyU
      · exact Or.inl hyU'
      · right
        rw [harc_map] at hyM
        simp only [arc, mem_image, mem_range, mem_Ico] at hyA hyM ⊢
        obtain ⟨i, hi, rfl⟩ := hyA
        obtain ⟨j, ⟨hj1, hj2⟩, heq⟩ := hyM
        have hiq : i < q := lt_trans hi hrq
        have hjq : j < q := lt_of_lt_of_le hj2 hrq
        have hij : i = j := orbitSet_pow_eq_self hq hord hx₀_move hiq hjq heq.symm
        exact ⟨i, ⟨hij ▸ hj1, hi⟩, rfl⟩
    · rintro (hyU | hyI)
      · exact ⟨Or.inl hyU, Or.inl hyU⟩
      · simp only [mem_image, mem_Ico] at hyI
        obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hyI
        refine ⟨Or.inr (mem_image.mpr ⟨i, mem_range.mpr hi2, rfl⟩), Or.inr ?_⟩
        rw [harc_map]
        exact mem_image.mpr ⟨i, mem_Ico.mpr ⟨hi1, Nat.lt_succ_of_lt hi2⟩, rfl⟩
  have hdisj_UI : Disjoint U ((Ico 1 r).image (fun i => (g ^ i) x₀)) := by
    refine hdisj_Uarc.mono_right ?_
    intro y hy
    simp only [arc, mem_image, mem_Ico, mem_range] at hy ⊢
    obtain ⟨i, ⟨_, hi2⟩, rfl⟩ := hy
    exact ⟨i, hi2, rfl⟩
  have hIcard : ((Ico 1 r).image (fun i => (g ^ i) x₀)).card = r - 1 := by
    rw [card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj heq
    simp only [mem_coe, mem_Ico] at hi hj
    exact orbitSet_pow_eq_self hq hord hx₀_move (lt_trans hi.2 hrq) (lt_trans hj.2 hrq) heq
  have hinter_card : (s.val ∩ gs.val).card = k - 1 := by
    rw [hinter_eq, card_union_of_disjoint hdisj_UI, hUcard, hIcard]
    omega
  exact isAdmissible_adj_ne hc hsne hinter_card (hg s).symm

/-- **Universal Large-Prime Exclusion Theorem**:
For EVERY `k ≥ 1`, EVERY admissible `(k + 1)`-colouring `c`, and EVERY prime `q > k + 1`:
`q` does NOT divide `|AutColoring k c|`.
At `k = 16`: unconditionally rules out `q ∈ {19, 23, 29, 31}` with zero computer search! -/
theorem autColoring_no_prime_gt_succ {k q : ℕ} (hk : 0 < k)
    {c : KSub (2 * k) k → Fin (k + 1)} (hc : IsAdmissible k c)
    (hq : Nat.Prime q) (hgt : k + 1 < q) :
    ¬ (q ∣ Fintype.card (AutColoring k c)) := by
  intro hdvd
  have : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card (G := AutColoring k c) q hdvd
  have hg1_ord : orderOf g.1 = q := by
    rwa [Subgroup.orderOf_coe]
  -- Image σ = colorPermHom hk hc g in Perm (Fin (k + 1)) has order dividing both q and (k + 1)!
  set σ := colorPermHom hk hc g
  have hσ_dvd_q : orderOf σ ∣ q := by
    have h1 := orderOf_map_dvd (colorPermHom hk hc) g
    rwa [hg_ord] at h1
  have hσ_dvd_fact : orderOf σ ∣ (k + 1)! := by
    have h1 := orderOf_dvd_card (x := σ)
    rwa [Fintype.card_perm, Fintype.card_fin] at h1
  have hq_ndvd_fact : ¬ (q ∣ (k + 1)!) := by
    rw [Nat.Prime.dvd_factorial hq]
    omega
  have hσ_eq1 : σ = 1 := by
    rcases (Nat.dvd_prime hq).mp hσ_dvd_q with h1 | hq_eq
    · exact orderOf_eq_one_iff.mp h1
    · exfalso; rw [hq_eq] at hσ_dvd_fact; exact hq_ndvd_fact hσ_dvd_fact
  have hg_fix : g.1 ∈ ColorFixingSubgroup k c :=
    (mem_ker_colorPermHom_iff hk hc g).mp hσ_eq1
  have ⟨hq_dvd_k, _⟩ := colorFixing_prime_order_dvd_and_fpf hk hc hg_fix hq hg1_ord
  have hq_le_k : q ≤ k := Nat.le_of_dvd hk hq_dvd_k
  omega

end ColorFixingAndLargePrimes

section UniversalSteinerAndGap

/-- **Universal Fixed-Point Subdesign Lemma**:
For any `S(k - 1, k, 2 * k)` (`k ≥ 2`) and any non-identity `g ∈ AutSteiner B`,
either `|Fix g| ≤ k - 2`, or (`|Fix g| = k` and `Fix g ∈ B`). -/
theorem autSteiner_fix_card_le_or_eq {k : ℕ} (hk : 2 ≤ k)
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B)
    {g : Equiv.Perm (Fin (2 * k))} (hg : g ∈ AutSteiner B) (hne : g ≠ 1) :
    (fixFinset g).card ≤ k - 2 ∨ ((fixFinset g).card = k ∧ fixFinset g ∈ B) := by
  set F := fixFinset g
  set f := F.card
  have hf_le : f ≤ 2 * k := by simpa [Fintype.card_fin] using card_le_univ F
  have hf_lt : f < 2 * k := by
    by_contra hge
    have hfeq : f = 2 * k := by omega
    have hFuniv : F = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfeq)
    apply hne
    exact Equiv.ext fun x => mem_fixFinset.mp (show x ∈ F by rw [hFuniv]; exact mem_univ x)
  have hfix_sub : ∀ T : Finset (Fin (2 * k)), T ⊆ F → T.card = k - 1 →
      ∃ b ∈ B, T ⊆ b ∧ b ⊆ F := by
    intro T hTF hTc
    obtain ⟨b, ⟨hbB, hTb⟩, huniq⟩ := hB.2 T hTc
    have hTmap : T.map g.toEmbedding = T := by
      ext x; simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [mem_fixFinset.mp (hTF ha)]
      · intro hx; exact ⟨x, hx, mem_fixFinset.mp (hTF hx)⟩
    have hgb_mem : b.map g.toEmbedding ∈ B := (hg b).mpr hbB
    have hT_in_gb : T ⊆ b.map g.toEmbedding := by
      rw [← hTmap]; exact map_subset_map.mpr hTb
    have hgb_eq : b.map g.toEmbedding = b := huniq _ ⟨hgb_mem, hT_in_gb⟩
    have hsdiff : (b \ T).card = 1 := by rw [card_sdiff_of_subset hTb, hB.1 b hbB, hTc]; omega
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp hsdiff
    have hx_in : x ∈ b \ T := by rw [hx_eq]; exact mem_singleton_self x
    have hxb : x ∈ b := (mem_sdiff.mp hx_in).1
    have hxT : x ∉ T := (mem_sdiff.mp hx_in).2
    have hgx_in : g x ∈ b \ T := by
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [← hgb_eq]; exact mem_map.mpr ⟨x, hxb, rfl⟩
      · intro hgxT
        have h1 : g x ∈ T.map g.toEmbedding := by rwa [hTmap]
        obtain ⟨a, haT, hga⟩ := mem_map.mp h1
        exact hxT ((g.injective hga) ▸ haT)
    rw [hx_eq, mem_singleton] at hgx_in
    have hxF : x ∈ F := mem_fixFinset.mpr hgx_in
    refine ⟨b, hbB, hTb, fun y hy => ?_⟩
    by_cases hyT : y ∈ T
    · exact hTF hyT
    · have : y ∈ b \ T := mem_sdiff.mpr ⟨hy, hyT⟩
      rw [hx_eq, mem_singleton] at this
      exact this ▸ hxF
  by_cases h1 : f ≤ k - 2
  · exact Or.inl h1
  · by_cases h2 : f = k - 1
    · exfalso
      obtain ⟨b, hbB, -, hbF⟩ := hfix_sub F subset_rfl h2
      have := card_le_card hbF
      rw [hB.1 b hbB] at this
      omega
    · by_cases h3 : f = k
      · right
        refine ⟨h3, ?_⟩
        obtain ⟨T, hTF, hTc⟩ := exists_subset_card_eq (s := F) (n := k - 1) (by omega)
        obtain ⟨b, hbB, -, hbF⟩ := hfix_sub T hTF hTc
        have hbeq : b = F := eq_of_subset_of_card_le hbF (by rw [hB.1 b hbB]; exact le_of_eq h3)
        rwa [← hbeq]
      · exfalso
        -- k < f < 2 * k: restrict B to F ≃ Fin f to get IsSteiner (k - 1) k f, contradicting steiner_no_subdesign_between!
        have hlo : k < f := by omega
        let e : Fin f ≃ {x // x ∈ F} := (F.orderIsoOfFin rfl).toEquiv
        let emb : Fin f ↪ Fin (2 * k) := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
        let Bf : Finset (Finset (Fin f)) :=
          univ.filter fun b => b.map emb ∈ B
        have hBf : IsSteiner (k - 1) k f Bf := by
          refine ⟨fun b hb => ?_, fun T hTc => ?_⟩
          · have hbB : b.map emb ∈ B := (mem_filter.mp hb).2
            have := hB.1 _ hbB
            simpa using this
          · have hTF : T.map emb ⊆ F := by
              intro x hx
              obtain ⟨i, _, rfl⟩ := mem_map.mp hx
              exact (e i).2
            obtain ⟨b, hbB, hTb, hbF⟩ := hfix_sub (T.map emb) hTF (by simpa using hTc)
            let b' : Finset (Fin f) := univ.filter fun i => emb i ∈ b
            have hb'map : b'.map emb = b := by
              ext x
              simp only [b', mem_map, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hxb
                have heq : emb (e.symm ⟨x, hbF hxb⟩) = x :=
                  congrArg Subtype.val (e.apply_symm_apply ⟨x, hbF hxb⟩)
                exact ⟨e.symm ⟨x, hbF hxb⟩, by rwa [heq], heq⟩
            refine ⟨b', ⟨mem_filter.mpr ⟨mem_univ b', by rwa [hb'map]⟩, ?_⟩, ?_⟩
            · intro i hi
              exact mem_filter.mpr ⟨mem_univ i, hTb (mem_map.mpr ⟨i, hi, rfl⟩)⟩
            · rintro c ⟨hcBf, hTc'⟩
              have hcB : c.map emb ∈ B := (mem_filter.mp hcBf).2
              have hTsub : T.map emb ⊆ c.map emb := map_subset_map.mpr hTc'
              have hceq : c.map emb = b := by
                obtain ⟨b₀, -, huniq⟩ := hB.2 (T.map emb) (by simpa using hTc)
                exact (huniq _ ⟨hcB, hTsub⟩).trans (huniq _ ⟨hbB, hTb⟩).symm
              ext i
              have : emb i ∈ c.map emb ↔ emb i ∈ b'.map emb := by rw [hceq, hb'map]
              simpa only [mem_map, emb.injective.eq_iff, exists_eq_right] using this
        exact steiner_no_subdesign_between hk hlo hf_lt ⟨Bf, hBf⟩

/-- For any prime `p = k + 1` (`k ≥ 2`), `p` never divides `|AutSteiner B|` for any `S(k - 1, k, 2 * k)`. -/
theorem autSteiner_no_order_succ {k : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime (k + 1))
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B) :
    ¬ ((k + 1) ∣ Fintype.card (AutSteiner B)) := by
  intro hdvd
  have : Fact (Nat.Prime (k + 1)) := ⟨hp⟩
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card (G := AutSteiner B) (k + 1) hdvd
  have hg1_ord : orderOf g.1 = k + 1 := by rwa [Subgroup.orderOf_coe]
  have hne : g.1 ≠ 1 := by intro h; rw [h, orderOf_one] at hg1_ord; omega
  have hdecomp := prime_order_cycle_decomp hp hg1_ord
  have hc_pos : 1 ≤ (cycleOrbits g.1 (k + 1)).card := by
    by_contra h0
    have hc0 : (cycleOrbits g.1 (k + 1)).card = 0 := by omega
    have hfeq : (fixFinset g.1).card = 2 * k := by rw [hc0, zero_mul, zero_add] at hdecomp; exact hdecomp
    have hFuniv : fixFinset g.1 = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfeq)
    apply hne
    exact Equiv.ext fun x => mem_fixFinset.mp (by rw [hFuniv]; exact mem_univ x)
  have hc1 : (cycleOrbits g.1 (k + 1)).card = 1 := by nlinarith
  have hf_eq : (fixFinset g.1).card = k - 1 := by rw [hc1, one_mul] at hdecomp; omega
  rcases autSteiner_fix_card_le_or_eq hk hB g.2 hne with hle | ⟨heq, _⟩ <;> omega

/-- Modular congruence helper: for `g ∈ AutSteiner B` of prime order `q` and any `g`-invariant `S`,
`#(B.filter (S ⊆ ·)) ≡ #(g-fixed blocks in B containing S) [MOD q]`. -/
lemma steiner_fixed_blocks_modEq {k q : ℕ} (hq : Nat.Prime q)
    {B : Finset (Finset (Fin (2 * k)))} {g : Equiv.Perm (Fin (2 * k))}
    (hg : g ∈ AutSteiner B) (hord : orderOf g = q)
    {S : Finset (Fin (2 * k))} (hS : S.map g.toEmbedding = S) :
    (B.filter (S ⊆ ·)).card ≡
      (B.filter fun b => S ⊆ b ∧ b.map g.toEmbedding = b).card [MOD q] := by
  let Bset := B.filter (S ⊆ ·)
  let Bfix := B.filter fun b => S ⊆ b ∧ b.map g.toEmbedding = b
  let Bmov := B.filter fun b => S ⊆ b ∧ b.map g.toEmbedding ≠ b
  have hunion : Bset = Bfix ∪ Bmov := by
    ext b; simp only [Bset, Bfix, Bmov, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Bfix Bmov := by
    rw [disjoint_left]; intro b h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hcard_split : Bset.card = Bfix.card + Bmov.card := by
    rw [hunion, card_union_of_disjoint hdisj]
  -- Partition Bmov into orbits of size q under b ↦ b.map g.toEmbedding
  have hgq : g ^ q = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  let act : ℕ → Finset (Fin (2 * k)) → Finset (Fin (2 * k)) :=
    fun i b => b.map (g ^ i).toEmbedding
  have hact_mem : ∀ i b, b ∈ Bmov → act i b ∈ Bmov := by
    intro i
    induction i with
    | zero => intro b hb; simpa [act, Equiv.Perm.one_def] using hb
    | succ i ih =>
      intro b hb
      have h1 := ih b hb
      have hstep : act (i + 1) b = (act i b).map g.toEmbedding := by
        ext x; simp only [act, mem_map, Equiv.toEmbedding_apply, pow_succ', Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨(g ^ i) a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      rw [hstep]
      obtain ⟨hbB, hSb, hne⟩ := mem_filter.mp h1
      refine mem_filter.mpr ⟨(hg _).mpr hbB, ?_, ?_⟩
      · rw [← hS]; exact map_subset_map.mpr hSb
      · intro heq
        apply hne
        ext x
        have hiff : g x ∈ (act i b).map g.toEmbedding ↔ g x ∈ ((act i b).map g.toEmbedding).map g.toEmbedding := by
          rw [heq]
        simpa only [mem_map, Equiv.toEmbedding_apply, g.injective.eq_iff, exists_eq_right] using hiff.symm
  have hact_inj : ∀ b ∈ Bmov, ∀ i < q, ∀ j < q, act i b = act j b → i = j := by
    intro b hb i hi j hj heq
    wlog hle : i ≤ j generalizing i j
    · exact (this j hj i hi heq.symm (le_of_not_ge hle)).symm
    by_contra hne
    set d := j - i
    have hd_pos : 0 < d := by omega
    have hd_lt : d < q := by omega
    have hact_add : ∀ r s c, act (r + s) c = act r (act s c) := by
      intro r s c
      ext x; simp only [act, mem_map, Equiv.toEmbedding_apply, pow_add, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨(g ^ s) a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    have hgd : act d b = b := by
      have h1 : act j b = act i (act d b) := by rw [← hact_add, show i + d = j by omega]
      rw [h1] at heq
      ext x
      have hiff : (g ^ i) x ∈ act i (act d b) ↔ (g ^ i) x ∈ act i b := by rw [heq]
      simpa only [act, mem_map, Equiv.toEmbedding_apply, (g ^ i).injective.eq_iff, exists_eq_right] using hiff
    obtain ⟨u, hu⟩ := exists_mul_emod_eq_one_of_prime hq hd_pos hd_lt
    have hpow_fix : ∀ m, act (d * m) b = b := by
      intro m; induction m with
      | zero => ext x; simp [act, Equiv.Perm.one_def]
      | succ m ih => rw [Nat.mul_succ, add_comm, hact_add, ih, hgd]
    have h1 := hpow_fix u
    have hdiv : d * u = q * (d * u / q) + (d * u) % q := (Nat.div_add_mod _ _).symm
    rw [hu] at hdiv
    have h1' : act (d * u) b = b.map g.toEmbedding := by
      unfold act
      rw [hdiv, pow_add, pow_mul, hgq, one_pow, one_mul, pow_one]
    rw [h1'] at h1
    exact (mem_filter.mp hb).2.2 h1
  let orbB : Finset (Fin (2 * k)) → Finset (Finset (Fin (2 * k))) := fun b => (range q).image (fun i => act i b)
  let orbs := Bmov.image orbB
  have horb_eq : ∀ b c, c ∈ orbB b → orbB c = orbB b := by
    intro b c hc
    simp only [orbB, mem_image, mem_range] at hc
    obtain ⟨m, hm, rfl⟩ := hc
    ext z
    simp only [orbB, mem_image, mem_range]
    have hact_add : ∀ r s u, act (r + s) u = act r (act s u) := by
      intro r s u; ext x; simp only [act, mem_map, Equiv.toEmbedding_apply, pow_add, Equiv.Perm.mul_apply]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨(g ^ s) a, ⟨a, ha, rfl⟩, h⟩, fun ⟨y, ⟨a, ha, h1⟩, h2⟩ => ⟨a, ha, h1 ▸ h2⟩⟩
    have hact_mod : ∀ r u, act (r % q) u = act r u := by
      intro r u
      have hdiv : r = q * (r / q) + r % q := (Nat.div_add_mod r q).symm
      conv_rhs => rw [hdiv]
      simp only [act, pow_add, pow_mul, hgq, one_pow, one_mul]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(j + m) % q, Nat.mod_lt _ hq.pos, by rw [hact_mod, hact_add]⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(j + q - m) % q, Nat.mod_lt _ hq.pos, ?_⟩
      rw [← hact_add, ← hact_mod]
      have : ((j + q - m) % q + m) % q = j := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + q - m + m = j + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [this]
  have horbs_disj : (orbs : Set (Finset (Finset (Fin (2 * k))))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [orbs, mem_coe, mem_image] at hO₁ hO₂
    obtain ⟨b₁, _, rfl⟩ := hO₁
    obtain ⟨b₂, _, rfl⟩ := hO₂
    rw [Function.onFun, id, disjoint_left]
    intro c hc1 hc2
    exact hne ((horb_eq b₁ c hc1).symm.trans (horb_eq b₂ c hc2))
  have hbiUnion : orbs.biUnion id = Bmov := by
    ext c
    simp only [mem_biUnion, orbs, mem_image, id]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hc⟩
      simp only [orbB, mem_image, mem_range] at hc
      obtain ⟨i, _, rfl⟩ := hc
      exact hact_mem i b hb
    · intro hc
      exact ⟨orbB c, ⟨c, hc, rfl⟩, mem_image.mpr ⟨0, mem_range.mpr hq.pos, by ext x; simp [act, Equiv.Perm.one_def]⟩⟩
  have hBmov_dvd : q ∣ Bmov.card := by
    rw [← hbiUnion, card_biUnion horbs_disj]
    have hpt : ∀ O ∈ orbs, O.card = q := by
      intro O hO
      simp only [orbs, mem_image] at hO
      obtain ⟨b, hb, rfl⟩ := hO
      rw [card_image_of_injOn, card_range]
      intro i hi j hj heq
      exact hact_inj b hb i (mem_range.mp (mem_coe.mp hi)) j (mem_range.mp (mem_coe.mp hj)) heq
    simp only [id]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
    exact dvd_mul_left q orbs.card
  rw [hcard_split]
  obtain ⟨t, ht⟩ := hBmov_dvd
  rw [ht]
  change (Bfix.card + q * t) % q = Bfix.card % q
  rw [Nat.add_mul_mod_self_left]

/-- **Universal Prime-Order Automorphism Gap Theorem (Single Steiner Systems)**:
For EVERY odd prime `p = k + 1 ≥ 5` (so `k ≥ 4` is even) and EVERY prime `q` in
`(2 * k / 3, k + 1] \ {k - 1}`, NO Steiner system `S(k - 1, k, 2 * k)` admits an automorphism
of order `q` (`¬ (q ∣ |AutSteiner B|)`).
Sharp at `q = k - 1`: Witt `W_12 = S(5, 6, 12)` has `k = 6` and order-5 automorphisms! -/
theorem autSteiner_universal_prime_gap {k q : ℕ} (hk : 4 ≤ k) (hp : Nat.Prime (k + 1))
    (hq : Nat.Prime q) (hlo : 2 * k < 3 * q) (hhi : q ≤ k + 1) (hne_pred : q ≠ k - 1)
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B) :
    ¬ (q ∣ Fintype.card (AutSteiner B)) := by
  by_cases hq_eq : q = k + 1
  · subst hq_eq; exact autSteiner_no_order_succ (by omega) hp hB
  have hkeven : Even k := by
    have hp_odd := hp.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hq_ne_k : q ≠ k := by
    intro h
    obtain ⟨m, hm⟩ := hkeven
    have h2 : 2 ∣ q := ⟨m, by omega⟩
    have : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2).symm
    omega
  have hq_le : q ≤ k - 2 := by omega
  have hq_ge3 : 3 ≤ q := by omega
  intro hdvd
  have : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card (G := AutSteiner B) q hdvd
  have hg1_ord : orderOf g.1 = q := by rwa [Subgroup.orderOf_coe]
  have hne : g.1 ≠ 1 := by intro h; rw [h, orderOf_one] at hg1_ord; omega
  have hdecomp := prime_order_cycle_decomp hq hg1_ord
  set c_cnt := (cycleOrbits g.1 q).card
  set f := (fixFinset g.1).card
  have hc_pos : 1 ≤ c_cnt := by
    by_contra h0
    have hc0 : c_cnt = 0 := by omega
    have hfeq : f = 2 * k := by rw [hc0, zero_mul, zero_add] at hdecomp; exact hdecomp
    have hFuniv : fixFinset g.1 = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfeq)
    apply hne
    exact Equiv.ext fun x => mem_fixFinset.mp (by rw [hFuniv]; exact mem_univ x)
  have hc_le2 : c_cnt ≤ 2 := by nlinarith
  -- Case c_cnt = 1 gives f = 2*k - q > k, impossible by autSteiner_fix_card_le_or_eq!
  have hc_eq2 : c_cnt = 2 := by
    by_contra hne2
    have hc1 : c_cnt = 1 := by omega
    have hf_gt : k < f := by rw [hc1, one_mul] at hdecomp; omega
    rcases autSteiner_fix_card_le_or_eq (by omega) hB g.2 hne with hle | ⟨heq, _⟩ <;> omega
  have hf_eq : f = 2 * k - 2 * q := by rw [hc_eq2] at hdecomp; omega
  -- Choose S ⊆ fixFinset g.1 of size k - q < k (possible since k - q ≤ 2*k - 2*q = f)
  obtain ⟨S, hSF, hScard⟩ := exists_subset_card_eq (s := fixFinset g.1) (n := k - q) (by omega)
  have hSmap : S.map g.1.toEmbedding = S := by
    ext x; simp only [mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ (mem_fixFinset.mp (hSF ha)).symm ▸ ha,
           fun hx => ⟨x, hx, mem_fixFinset.mp (hSF hx)⟩⟩
  -- Every g.1-fixed block b containing S must be of the form C ∪ S for one of the 2 q-cycles C!
  let Bfix := B.filter fun b => S ⊆ b ∧ b.map g.1.toEmbedding = b
  have hBfix_le2 : Bfix.card ≤ 2 := by
    have hsub : Bfix ⊆ (cycleOrbits g.1 q).image (fun C => C ∪ S) := by
      intro b hb
      obtain ⟨hbB, hSb, hbmap⟩ := mem_filter.mp hb
      obtain ⟨A, F₀, hAsub, hF₀, hbeq, hbcard⟩ := inv_subset_decomp hq hg1_ord hbmap
      have hbc : b.card = k := hB.1 b hbB
      have hA_le2 : A.card ≤ 2 := (card_le_card hAsub).trans (le_of_eq hc_eq2)
      have hSF₀ : S ⊆ F₀ := by
        intro x hx
        have hxb : x ∈ b := hSb hx
        rw [hbeq, mem_union] at hxb
        rcases hxb with hxA | hxF₀
        · exfalso
          have h1 : x ∈ (cycleOrbits g.1 q).biUnion id := by
            simp only [mem_biUnion, id] at hxA ⊢
            obtain ⟨C, hC, hxC⟩ := hxA
            exact ⟨C, hAsub hC, hxC⟩
          rw [cycleOrbits_biUnion_eq hg1_ord hq.pos, mem_sdiff] at h1
          exact h1.2 (hSF hx)
        · exact hxF₀
      have hA_eq1 : A.card = 1 := by
        have hF₀le : F₀.card ≤ f := card_le_card hF₀
        have hF₀ge : k - q ≤ F₀.card := by rw [← hScard]; exact card_le_card hSF₀
        nlinarith
      obtain ⟨C, hAeq⟩ := card_eq_one.mp hA_eq1
      have hCmem : C ∈ cycleOrbits g.1 q := hAsub (by rw [hAeq]; exact mem_singleton_self C)
      have hF₀eq : F₀ = S := (eq_of_subset_of_card_le hSF₀ (by rw [hA_eq1, one_mul] at hbcard; omega)).symm
      rw [mem_image]
      refine ⟨C, hCmem, ?_⟩
      rw [hbeq, hAeq, hF₀eq]
      simp
    have hle := card_le_card hsub
    exact hle.trans (card_image_le.trans (le_of_eq hc_eq2))
  -- Modular congruence: Bfix.card * (k + 1) ≡ (k + q).choose q ≡ 2 [MOD q]!
  have hmod1 := steiner_fixed_blocks_modEq hq g.2 hg1_ord hSmap
  have hrep := steiner_card_containing_double (by omega) hB S (by omega)
  rw [hScard] at hrep
  have hsub1 : 2 * k - (k - q) = k + q := by omega
  have hsub2 : k - (k - q) = q := by omega
  rw [hsub1, hsub2] at hrep
  have hmod2 : Bfix.card * (k + 1) ≡ (k + q).choose q [MOD q] := by
    rw [← hrep]
    exact (hmod1.symm).mul_right (k + 1)
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := k + q) (k := q) (p := q)
  have hkq_mod : (k + q) % q = k - q := by
    have : k + q = (k - q) + q * 2 := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hkq_div : (k + q) / q = 2 := by
    have : k + q = (k - q) + q * 2 := by omega
    rw [this, Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hq_mod : q % q = 0 := Nat.mod_self q
  have hq_div : q / q = 1 := Nat.div_self hq.pos
  rw [hkq_mod, hkq_div, hq_mod, hq_div, Nat.choose_zero_right, Nat.choose_one_right, one_mul] at hlucas
  have hfinal : Bfix.card * (k + 1) ≡ 2 [MOD q] := hmod2.trans hlucas
  -- Test the only 3 possible values Bfix.card ∈ {0, 1, 2}!
  have hcases : Bfix.card = 0 ∨ Bfix.card = 1 ∨ Bfix.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0, zero_mul] at hfinal
    change 0 % q = 2 % q at hfinal
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hfinal
    omega
  · rw [h1, one_mul] at hfinal
    change (k + 1) % q = 2 % q at hfinal
    have hk_mod : (k + 1) % q = k + 1 - q := by
      conv_lhs => rw [show k + 1 = (k + 1 - q) + q * 1 by omega]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hk_mod, Nat.mod_eq_of_lt (by omega)] at hfinal
    omega
  · rw [h2] at hfinal
    change (2 * (k + 1)) % q = 2 % q at hfinal
    -- Since q < k < 2*q, write k = q + r with 2 ≤ r ≤ q - 1, so 2*(k + 1) = 2*q + 2*(r + 1)
    have hq_dvd : q ∣ 2 * k := by
      have hsub_eq : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hsub_eq] at hfinal
      have hmod0 : (2 * k + 2) % q = (0 + 2) % q := by simpa using hfinal
      have hme : 2 * k + 2 ≡ 0 + 2 [MOD q] := hmod0
      exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' 2 hme)
    rcases hq.dvd_mul.mp hq_dvd with hq2 | hqk
    · have := Nat.le_of_dvd (by decide) hq2; omega
    · obtain ⟨t, ht⟩ := hqk
      -- q * t = k with q < k < 2 * q is impossible!
      have ht2 : 2 ≤ t := by
        by_contra hlt
        have ht1 : t = 0 ∨ t = 1 := by omega
        rcases ht1 with rfl | rfl <;> omega
      nlinarith

/-- **Universal Prime-Order Automorphism Gap Theorem (Large Sets / Colourings)**:
For EVERY odd prime `p = k + 1 ≥ 5` and EVERY prime `q` with `2 * k < 3 * q`, `q ≤ k - 2`:
`¬ (q ∣ |AutColoring k c|)`. -/
theorem autColoring_universal_prime_gap {k q : ℕ} (hk : 4 ≤ k) (hp : Nat.Prime (k + 1))
    (hq : Nat.Prime q) (hlo : 2 * k < 3 * q) (hhi : q ≤ k - 2)
    {c : KSub (2 * k) k → Fin (k + 1)} (hc : IsAdmissible k c) :
    ¬ (q ∣ Fintype.card (AutColoring k c)) := by
  intro hdvd
  have : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card (G := AutColoring k c) q hdvd
  set σ := colorPermHom (by omega) hc g
  have hσ_dvd_q : orderOf σ ∣ q := by
    have h1 := orderOf_map_dvd (colorPermHom (by omega) hc) g
    rwa [hg_ord] at h1
  -- σ acts on Fin (k + 1); since q ∤ (k + 1) (both distinct primes), σ must fix some colour i!
  have hex_fix : ∃ i : Fin (k + 1), σ i = i := by
    rcases (Nat.dvd_prime hq).mp hσ_dvd_q with h1 | hord_σ
    · have hσ1 : σ = 1 := orderOf_eq_one_iff.mp h1
      exact ⟨0, by simp [hσ1]⟩
    · have hdec := prime_order_cycle_decomp hq hord_σ
      have hf_pos : 0 < (fixFinset σ).card := by
        by_contra h0
        have hq_dvd_p : q ∣ k + 1 := ⟨(cycleOrbits σ q).card, by rw [mul_comm]; omega⟩
        have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p
        omega
      obtain ⟨i, hi⟩ := card_pos.mp hf_pos
      exact ⟨i, mem_fixFinset.mp hi⟩
  obtain ⟨i, hi⟩ := hex_fix
  have hg_st : g.1 ∈ AutSteiner (colorClass k c i) :=
    colorClass_mem_autSteiner_of_fix (by omega) hc g i hi
  have hg_ord_st : orderOf (⟨g.1, hg_st⟩ : AutSteiner (colorClass k c i)) = q := by
    rw [← Subgroup.orderOf_coe (H := AutSteiner (colorClass k c i)) ⟨g.1, hg_st⟩,
        Subgroup.orderOf_coe (H := AutColoring k c) g, hg_ord]
  have hq_dvd_st : q ∣ Fintype.card (AutSteiner (colorClass k c i)) := by
    rw [← hg_ord_st]
    exact orderOf_dvd_card
  exact autSteiner_universal_prime_gap hk hp hq hlo (by omega) (by omega)
    (colorClass_isSteiner (by omega) hc i) hq_dvd_st

/-- **Universal Dihedral Action Obstruction (Single Steiner Systems)**:
For EVERY even `k ≥ 4`, NO single Steiner system `S(k - 1, k, 2 * k)` admits the specific
shift-and-reflection dihedral action of `D_{2k - 1}` on `Fin (2 * k)` (fixing point `2 * k - 1`,
with shift `x ↦ x + 1` and reflection `x ↦ -x` on `0 .. 2 * k - 2`).
At `k = 16`: rules out this standard point-fixing `D_31` action (and hence standard `AGL(1, 31)`
and `PGL(2, 31)` actions containing it) even for a single `S(15, 16, 32)`. -/
theorem autSteiner_no_dihedral {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B)
    (σ τ : Equiv.Perm (Fin (2 * k)))
    (hσ_fix : σ ⟨2 * k - 1, by omega⟩ = ⟨2 * k - 1, by omega⟩)
    (hσ_shift : ∀ i : ℕ, (hi : i < 2 * k - 1) →
      σ ⟨i, by omega⟩ = ⟨(i + 1) % (2 * k - 1), by have := Nat.mod_lt (i + 1) (by omega : 0 < 2 * k - 1); omega⟩)
    (_hτ_fix : τ ⟨2 * k - 1, by omega⟩ = ⟨2 * k - 1, by omega⟩)
    (hτ_refl : ∀ i : ℕ, (hi : i < 2 * k - 1) →
      τ ⟨i, by omega⟩ = ⟨(2 * k - 1 - i) % (2 * k - 1), by have := Nat.mod_lt (2 * k - 1 - i) (by omega : 0 < 2 * k - 1); omega⟩) :
    ¬ (σ ∈ AutSteiner B ∧ τ ∈ AutSteiner B) := by
  rintro ⟨hσB, hτB⟩
  obtain ⟨m, hm⟩ := heven
  -- Let T consist of {0} ∪ {1 .. m-1} ∪ {2k-1-(m-1) .. 2k-2}, i.e., |T| = 1 + 2*(m-1) = k - 1,
  -- which is τ-invariant and misses ∞ = 2*k - 1 (the ONLY fixed point of τ outside T!).
  let infPt : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  let T : Finset (Fin (2 * k)) :=
    univ.filter fun x : Fin (2 * k) => x.1 ≤ m - 1 ∨ (2 * k - m ≤ x.1 ∧ x.1 < 2 * k - 1)
  have hinf_not_T : infPt ∉ T := by
    simp only [T, infPt, mem_filter, mem_univ, true_and]; omega
  have hT_card : T.card = k - 1 := by
    let A₁ : Finset (Fin (2 * k)) := (range m).attach.image fun i => ⟨i.1, by have := mem_range.mp i.2; omega⟩
    let A₂ : Finset (Fin (2 * k)) := (Ico (2 * k - m) (2 * k - 1)).attach.image fun i =>
      ⟨i.1, by have := (mem_Ico.mp i.2).2; omega⟩
    have hTeq : T = A₁ ∪ A₂ := by
      ext x
      simp only [T, A₁, A₂, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_attach,
        Fin.ext_iff, Subtype.exists, mem_range, mem_Ico]
      constructor
      · rintro (h1 | ⟨h2, h3⟩)
        · exact Or.inl ⟨x.1, by omega, rfl⟩
        · exact Or.inr ⟨x.1, ⟨h2, h3⟩, rfl⟩
      · rintro (⟨i, hi, hix⟩ | ⟨i, ⟨hi1, hi2⟩, hix⟩)
        · left; omega
        · right; omega
    have hdisj : Disjoint A₁ A₂ := by
      rw [disjoint_left]; intro x h1 h2
      simp only [A₁, A₂, mem_image, mem_attach, true_and, Subtype.exists, mem_range, mem_Ico] at h1 h2
      obtain ⟨i, hi, rfl⟩ := h1
      obtain ⟨j, ⟨hj1, _⟩, heq⟩ := h2
      have : i = j := (congrArg Fin.val heq).symm
      omega
    have hc1 : A₁.card = m := by
      rw [card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)), card_attach, card_range]
    have hc2 : A₂.card = m - 1 := by
      rw [card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)), card_attach, Nat.card_Ico]
      omega
    rw [hTeq, card_union_of_disjoint hdisj, hc1, hc2]; omega
  have hT_τ : T.map τ.toEmbedding = T := by
    have hinv_T : ∀ x ∈ T, τ x ∈ T := by
      intro x hx
      simp only [T, mem_filter, mem_univ, true_and] at hx ⊢
      have hxlt : x.1 < 2 * k - 1 := by omega
      have hτx : τ x = ⟨(2 * k - 1 - x.1) % (2 * k - 1), by have := Nat.mod_lt (2 * k - 1 - x.1) (by omega : 0 < 2 * k - 1); omega⟩ :=
        hτ_refl x.1 hxlt
      rw [hτx]
      by_cases hx0 : x.1 = 0
      · left; simp [hx0]
      · have hmod : (2 * k - 1 - x.1) % (2 * k - 1) = 2 * k - 1 - x.1 := Nat.mod_eq_of_lt (by omega)
        change (2 * k - 1 - x.1) % (2 * k - 1) ≤ m - 1 ∨
            2 * k - m ≤ (2 * k - 1 - x.1) % (2 * k - 1) ∧ (2 * k - 1 - x.1) % (2 * k - 1) < 2 * k - 1
        rw [hmod]
        omega
    exact eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy; exact hinv_T x hx) (by simp)
  -- The unique block b₁ containing T is fixed by τ, so its extra point y ∉ T must be fixed by τ => y = infPt!
  obtain ⟨b₁, ⟨hb₁B, hTb₁⟩, huniq⟩ := hB.2 T hT_card
  have hb₁_τ : b₁.map τ.toEmbedding = b₁ := by
    refine huniq _ ⟨(hτB b₁).mpr hb₁B, ?_⟩
    rw [← hT_τ]; exact map_subset_map.mpr hTb₁
  have hsdiff : (b₁ \ T).card = 1 := by rw [card_sdiff_of_subset hTb₁, hB.1 b₁ hb₁B, hT_card]; omega
  obtain ⟨y, hy_eq⟩ := card_eq_one.mp hsdiff
  have hy_in : y ∈ b₁ \ T := by rw [hy_eq]; exact mem_singleton_self y
  have hyb₁ : y ∈ b₁ := (mem_sdiff.mp hy_in).1
  have hyT : y ∉ T := (mem_sdiff.mp hy_in).2
  have hτy_in : τ y ∈ b₁ \ T := by
    refine mem_sdiff.mpr ⟨by rw [← hb₁_τ]; exact mem_map.mpr ⟨y, hyb₁, rfl⟩, fun h => ?_⟩
    rw [← hT_τ] at h
    obtain ⟨a, haT, hτa⟩ := mem_map.mp h
    exact hyT ((τ.injective hτa) ▸ haT)
  rw [hy_eq, mem_singleton] at hτy_in
  have hy_inf : y = infPt := by
    by_contra hne
    have hylt : y.1 < 2 * k - 1 := by
      have : y.1 ≠ 2 * k - 1 := fun h => hne (Fin.ext h)
      omega
    have hτy := hτ_refl y.1 hylt
    rw [hτy_in] at hτy
    have hval : y.1 = (2 * k - 1 - y.1) % (2 * k - 1) := congrArg Fin.val hτy
    by_cases hy0 : y.1 = 0
    · apply hyT; simp only [T, mem_filter, mem_univ, true_and]; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval
      -- 2 * y.1 = 2 * k - 1 (odd!), impossible!
      omega
  have hb₁_eq : b₁ = insert infPt T := by
    ext z
    simp only [mem_insert]
    constructor
    · intro hz
      by_cases hzT : z ∈ T
      · exact Or.inr hzT
      · left
        have : z ∈ b₁ \ T := mem_sdiff.mpr ⟨hz, hzT⟩
        rw [hy_eq, mem_singleton, hy_inf] at this
        exact this
    · rintro (rfl | hzT)
      · exact hy_inf ▸ hyb₁
      · exact hTb₁ hzT
  -- Now b₂ = b₁.map σ is ALSO in B, distinct from b₁, yet shares k - 1 elements with b₁!
  let b₂ := b₁.map σ.toEmbedding
  have hb₂B : b₂ ∈ B := (hσB b₁).mpr hb₁B
  -- Specifically, every element of b₁ EXCEPT ⟨2 * k - m, ...⟩ lies in b₂!
  let dropPt : Fin (2 * k) := ⟨2 * k - m, by omega⟩
  have hdrop_in : dropPt ∈ b₁ := by
    rw [hb₁_eq]; refine mem_insert_of_mem ?_
    simp only [T, dropPt, mem_filter, mem_univ, true_and]; omega
  have hdrop_not_b₂ : dropPt ∉ b₂ := by
    simp only [b₂, mem_map, Equiv.toEmbedding_apply, not_exists, not_and]
    intro x hxb₁ hσx
    rw [hb₁_eq, mem_insert] at hxb₁
    rcases hxb₁ with rfl | hxT
    · rw [hσ_fix] at hσx
      have : 2 * k - 1 = 2 * k - m := congrArg Fin.val hσx
      omega
    · simp only [T, mem_filter, mem_univ, true_and] at hxT
      have hxlt : x.1 < 2 * k - 1 := by omega
      rw [hσ_shift x.1 hxlt] at hσx
      have hval : (x.1 + 1) % (2 * k - 1) = 2 * k - m := congrArg Fin.val hσx
      by_cases hlast : x.1 + 1 = 2 * k - 1
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hb₁_ne_b₂ : b₁ ≠ b₂ := fun h => hdrop_not_b₂ (h ▸ hdrop_in)
  have hsub_inter : b₁.erase dropPt ⊆ b₁ ∩ b₂ := by
    intro z hz
    obtain ⟨hzd, hzb₁⟩ := mem_erase.mp hz
    refine mem_inter.mpr ⟨hzb₁, ?_⟩
    rw [hb₁_eq, mem_insert] at hzb₁
    rcases hzb₁ with rfl | hzT
    · exact mem_map.mpr ⟨infPt, by rw [hb₁_eq]; exact mem_insert_self _ _, hσ_fix⟩
    · simp only [T, mem_filter, mem_univ, true_and] at hzT
      have hzdv : z.1 ≠ 2 * k - m := fun h => hzd (Fin.ext h)
      by_cases hz0 : z.1 = 0
      · -- preimage of 0 under σ is ⟨2*k - 2, _⟩ ∈ T!
        let prev : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
        refine mem_map.mpr ⟨prev, ?_, ?_⟩
        · rw [hb₁_eq]; apply mem_insert_of_mem
          simp only [T, prev, mem_filter, mem_univ, true_and]; omega
        · change σ ⟨2 * k - 2, by omega⟩ = z
          rw [hσ_shift (2 * k - 2) (by omega)]
          ext; simp [hz0, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
      · let prev : Fin (2 * k) := ⟨z.1 - 1, by omega⟩
        refine mem_map.mpr ⟨prev, ?_, ?_⟩
        · rw [hb₁_eq]; apply mem_insert_of_mem
          simp only [T, prev, mem_filter, mem_univ, true_and]; omega
        · change σ ⟨z.1 - 1, by omega⟩ = z
          rw [hσ_shift (z.1 - 1) (by omega)]
          ext
          have : (z.1 - 1 + 1) % (2 * k - 1) = z.1 := by
            rw [show z.1 - 1 + 1 = z.1 by omega, Nat.mod_eq_of_lt (by omega)]
          exact this
  have hinter_ge : k - 1 ≤ (b₁ ∩ b₂).card := by
    have h1 := card_le_card hsub_inter
    rw [card_erase_of_mem hdrop_in, hB.1 b₁ hb₁B] at h1
    exact h1
  exact hb₁_ne_b₂ (steiner_eq_of_inter_card_ge hB hb₁B hb₂B hinter_ge)

end UniversalSteinerAndGap

section ConjugacyAndInvolutionExclusion

/-- **General Conjugacy Lemma**: if `g ∈ AutColoring k c` (`k > 0`) fixes a `(k - 1)`-subset `R`
setwise (`R.map g = R`), then the number of fixed points of `g` outside `R` EQUALS the number
of colours fixed by `σ = colorPermHom hk hc g`. -/
theorem conjugacy_fix_card {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) (g : AutColoring k c)
    {R : Finset (Fin (2 * k))} (hRcard : R.card = k - 1) (hRmap : R.map g.1.toEmbedding = R) :
    ((univ \ R).filter fun x => g.1 x = x).card = (fixFinset (colorPermHom hk hc g)).card := by
  let extSet : Finset (Fin (2 * k)) := univ \ R
  have hg_ext : ∀ x ∈ extSet, g.1 x ∈ extSet := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hgxR => ?_⟩
    rw [← hRmap] at hgxR
    obtain ⟨a, haR, hga⟩ := mem_map.mp hgxR
    exact (mem_sdiff.mp hx).2 ((g.1.injective hga) ▸ haR)
  let colorMap : Fin (2 * k) → Fin (k + 1) := fun x =>
    if hx : x ∉ R then c ⟨insert x R, by rw [card_insert_of_notMem hx, hRcard]; omega⟩ else 0
  have hconj : ∀ x ∈ extSet, colorMap (g.1 x) = colorPermHom hk hc g (colorMap x) := by
    intro x hx
    have hxR : x ∉ R := (mem_sdiff.mp hx).2
    have hgxR : g.1 x ∉ R := (mem_sdiff.mp (hg_ext x hx)).2
    simp only [colorMap, hxR, hgxR, not_false_eq_true, ↓reduceDIte]
    have hspec := colorPermHom_spec hk hc g ⟨insert x R, by rw [card_insert_of_notMem hxR, hRcard]; omega⟩
    rw [← hspec]
    congr 1
    ext y
    simp only [permActKSub_val, mem_insert, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro (rfl | hyR)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · rw [← hRmap] at hyR
        obtain ⟨a, haR, rfl⟩ := mem_map.mp hyR
        exact ⟨a, Or.inr haR, rfl⟩
    · rintro ⟨a, rfl | haR, rfl⟩
      · exact Or.inl rfl
      · right; rw [← hRmap]; exact mem_map.mpr ⟨a, haR, rfl⟩
  -- colorMap restricts to a bijection between fixed points of g.1 in extSet and fixed points of colorPermHom hk hc g!
  refine card_nbij colorMap (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun i hi => ?_)
  · simp only [mem_coe, mem_filter] at hx
    have h1 := hconj x hx.1
    rw [hx.2] at h1
    exact mem_coe.mpr (mem_fixFinset.mpr h1.symm)
  · simp only [mem_coe, mem_filter] at hx₁ hx₂
    have hx₁R : x₁ ∉ R := (mem_sdiff.mp hx₁.1).2
    have hx₂R : x₂ ∉ R := (mem_sdiff.mp hx₂.1).2
    have hφ : c ⟨insert x₁ R, by rw [card_insert_of_notMem hx₁R, hRcard]; omega⟩ =
        c ⟨insert x₂ R, by rw [card_insert_of_notMem hx₂R, hRcard]; omega⟩ := by
      simpa only [colorMap, hx₁R, hx₂R, not_false_eq_true, ↓reduceDIte] using heq
    obtain ⟨x₀, -, huniq⟩ := extensions_bijective_colors hk hc R hRcard (colorMap x₁)
    have h1 : x₁ = x₀ := huniq x₁ ⟨hx₁R, by simp only [colorMap, hx₁R, not_false_eq_true, ↓reduceDIte]⟩
    have h2 : x₂ = x₀ := huniq x₂ ⟨hx₂R, by simp only [colorMap, hx₁R, not_false_eq_true, ↓reduceDIte] at hφ ⊢; exact hφ.symm⟩
    exact h1.trans h2.symm
  · have hi_fix : colorPermHom hk hc g i = i := mem_fixFinset.mp (mem_coe.mp hi)
    obtain ⟨x, ⟨hxR, hcx⟩, huniq⟩ := extensions_bijective_colors hk hc R hRcard i
    have hx_ext : x ∈ extSet := mem_sdiff.mpr ⟨mem_univ x, hxR⟩
    have hφx : colorMap x = i := by simp only [colorMap, hxR, not_false_eq_true, ↓reduceDIte, hcx]
    have hgx_fix : g.1 x = x := by
      have h1 := hconj x hx_ext
      rw [hφx, hi_fix] at h1
      have hgxR : g.1 x ∉ R := (mem_sdiff.mp (hg_ext x hx_ext)).2
      simp only [colorMap, hgxR, not_false_eq_true, ↓reduceDIte] at h1
      exact huniq (g.1 x) ⟨hgxR, h1⟩
    exact ⟨x, mem_coe.mpr (mem_filter.mpr ⟨hx_ext, hgx_fix⟩), hφx⟩

/-- **Unique Cycle-Decomposition Corollary of Conjugacy**:
For any prime-order `g ∈ AutColoring k c` (`orderOf g.1 = q`, `c_cnt` cycles, `f` fixed points),
any two valid decompositions `a₁ * q + b₁ = k - 1` and `a₂ * q + b₂ = k - 1` (`aᵢ ≤ c_cnt`, `bᵢ ≤ f`)
MUST satisfy `a₁ = a₂` and `b₁ = b₂`! -/
theorem conjugacy_unique_inv_decomp {k q : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) (g : AutColoring k c)
    (hq : Nat.Prime q) (hord : orderOf g.1 = q)
    {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ ≤ (cycleOrbits g.1 q).card) (hb₁ : b₁ ≤ (fixFinset g.1).card) (heq₁ : a₁ * q + b₁ = k - 1)
    (ha₂ : a₂ ≤ (cycleOrbits g.1 q).card) (hb₂ : b₂ ≤ (fixFinset g.1).card) (heq₂ : a₂ * q + b₂ = k - 1) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨R₁, -, hR₁map, hR₁c, hR₁f⟩ := exists_inv_subset_from hq hord subset_rfl ha₁ hb₁
  obtain ⟨R₂, -, hR₂map, hR₂c, hR₂f⟩ := exists_inv_subset_from hq hord subset_rfl ha₂ hb₂
  have h1 := conjugacy_fix_card hk hc g (hR₁c.trans heq₁) hR₁map
  have h2 := conjugacy_fix_card hk hc g (hR₂c.trans heq₂) hR₂map
  have hout : ∀ R : Finset (Fin (2 * k)),
      ((univ \ R).filter fun x => g.1 x = x).card + (R ∩ fixFinset g.1).card = (fixFinset g.1).card := by
    intro R
    have heq : (univ \ R).filter (fun x => g.1 x = x) = fixFinset g.1 \ (R ∩ fixFinset g.1) := by
      ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_inter, fixFinset]; tauto
    rw [heq, card_sdiff_of_subset inter_subset_right]
    have := card_le_card (inter_subset_right (s₁ := R) (s₂ := fixFinset g.1))
    omega
  have ho1 := hout R₁
  have ho2 := hout R₂
  rw [hR₁f] at ho1; rw [hR₂f] at ho2
  have hb_eq : b₁ = b₂ := by omega
  have ha_eq : a₁ = a₂ := by
    have : a₁ * q = a₂ * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq.pos this
  exact ⟨ha_eq, hb_eq⟩

/-- Helper: inclusion-exclusion over subsets of a family `P` of `t` pairwise disjoint 2-sets
(transposed pairs of an involution `τ`). -/
private lemma invol_transversal_ie {k : ℕ} (_hk : 2 ≤ k)
    {B : Finset (Finset (Fin (2 * k)))} (_hB : IsSteiner (k - 1) k (2 * k) B)
    (P : Finset (Finset (Fin (2 * k)))) (_hPdisj : (P : Set (Finset (Fin (2 * k)))).PairwiseDisjoint id)
    (_hP2 : ∀ e ∈ P, e.card = 2)
    (S₀ V₀ : Finset (Fin (2 * k))) (_hS₀V₀ : Disjoint S₀ V₀)
    (_hS₀P : Disjoint S₀ (P.biUnion id)) (_hV₀P : Disjoint V₀ (P.biUnion id)) :
    -- Weighted count of blocks b ∈ B with S₀ ⊆ b, Disjoint V₀ b, containing NO pair e ∈ P:
    ((B.filter fun b => S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) =
    ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
      ((B.filter fun b => S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b).card : ℤ) := by
  have hterm : ∀ b ∈ B,
      (if S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b) then (1 : ℤ) else 0) =
      ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
        (if S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b then 1 else 0) := by
    intro b _
    by_cases hSV : S₀ ⊆ b ∧ Disjoint V₀ b
    · let hit := P.filter (· ⊆ b)
      have hfilt : ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
            (if S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b then 1 else 0) =
          ∑ J ∈ hit.powerset, (-1 : ℤ) ^ J.card := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        have hfeq : P.powerset.filter (fun J => S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b) = hit.powerset := by
          ext J
          simp only [mem_filter, mem_powerset, hit]
          constructor
          · rintro ⟨hJP, hsub, _⟩ e heJ
            exact mem_filter.mpr ⟨hJP heJ, (subset_biUnion_of_mem id heJ).trans (subset_union_right.trans hsub)⟩
          · intro hJhit
            refine ⟨fun e he => (mem_filter.mp (hJhit he)).1, union_subset hSV.1 ?_, hSV.2⟩
            exact biUnion_subset.mpr fun e he => (mem_filter.mp (hJhit he)).2
        rw [hfeq]
      rw [hfilt]
      have halt : ∑ J ∈ hit.powerset, (-1 : ℤ) ^ J.card = if hit = ∅ then 1 else 0 := by
        have hprod := Finset.prod_add (s := hit) (f := fun _ => (-1 : ℤ)) (g := fun _ => (1 : ℤ))
        have h0 : ∏ _e ∈ hit, ((-1 : ℤ) + (1 : ℤ)) = if hit = ∅ then 1 else 0 := by
          by_cases he : hit = ∅
          · simp [he]
          · simp only [he, ↓reduceIte]
            obtain ⟨e, he'⟩ := nonempty_iff_ne_empty.mpr he
            exact prod_eq_zero he' (by norm_num)
        rw [← h0, hprod]
        refine sum_congr rfl fun J _ => by simp
      rw [halt]
      have hiff : (S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)) ↔ hit = ∅ := by
        simp only [hSV, true_and, hit, eq_empty_iff_forall_notMem, mem_filter]
        tauto
      by_cases h : hit = ∅
      · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr h) hn),
            ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd (hiff.mp hp) h),
            ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    · have hnot1 : ¬ (S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)) := fun h => hSV ⟨h.1, h.2.1⟩
      simp only [hnot1, ↓reduceIte]
      symm
      refine sum_eq_zero fun J _ => ?_
      have hnot2 : ¬ (S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b) :=
        fun h => hSV ⟨subset_union_left.trans h.1, h.2⟩
      simp [hnot2]
  have h1 : ((B.filter fun b => S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) =
      ∑ b ∈ B, (if S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b) then (1 : ℤ) else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h1, sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Same inclusion-exclusion on ALL `k`-subsets of `Fin (2 * k)`. -/
private lemma all_ksub_transversal_ie {k : ℕ}
    (P : Finset (Finset (Fin (2 * k))))
    (S₀ V₀ : Finset (Fin (2 * k))) :
    (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
      fun b => S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) =
    ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
      (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
        fun b => S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b).card : ℤ) := by
  let Kset := (univ : Finset (Fin (2 * k))).powersetCard k
  have hterm : ∀ b ∈ Kset,
      (if S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b) then (1 : ℤ) else 0) =
      ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
        (if S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b then 1 else 0) := by
    intro b _
    by_cases hSV : S₀ ⊆ b ∧ Disjoint V₀ b
    · let hit := P.filter (· ⊆ b)
      have hfilt : ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
            (if S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b then 1 else 0) =
          ∑ J ∈ hit.powerset, (-1 : ℤ) ^ J.card := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        have hfeq : P.powerset.filter (fun J => S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b) = hit.powerset := by
          ext J; simp only [mem_filter, mem_powerset, hit]
          constructor
          · rintro ⟨hJP, hsub, _⟩ e heJ
            exact mem_filter.mpr ⟨hJP heJ, (subset_biUnion_of_mem id heJ).trans (subset_union_right.trans hsub)⟩
          · intro hJhit
            refine ⟨fun e he => (mem_filter.mp (hJhit he)).1, union_subset hSV.1 ?_, hSV.2⟩
            exact biUnion_subset.mpr fun e he => (mem_filter.mp (hJhit he)).2
        rw [hfeq]
      rw [hfilt]
      have halt : ∑ J ∈ hit.powerset, (-1 : ℤ) ^ J.card = if hit = ∅ then 1 else 0 := by
        have hprod := Finset.prod_add (s := hit) (f := fun _ => (-1 : ℤ)) (g := fun _ => (1 : ℤ))
        have h0 : ∏ _e ∈ hit, ((-1 : ℤ) + (1 : ℤ)) = if hit = ∅ then 1 else 0 := by
          by_cases he : hit = ∅
          · simp [he]
          · simp only [he, ↓reduceIte]
            obtain ⟨e, he'⟩ := nonempty_iff_ne_empty.mpr he
            exact prod_eq_zero he' (by norm_num)
        rw [← h0, hprod]
        refine sum_congr rfl fun J _ => by simp
      rw [halt]
      have hiff : (S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)) ↔ hit = ∅ := by
        simp only [hSV, true_and, hit, eq_empty_iff_forall_notMem, mem_filter]
        tauto
      by_cases h : hit = ∅
      · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr h) hn),
            ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd (hiff.mp hp) h),
            ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    · have hnot1 : ¬ (S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)) := fun h => hSV ⟨h.1, h.2.1⟩
      simp only [hnot1, ↓reduceIte]
      symm
      refine sum_eq_zero fun J _ => ?_
      have hnot2 : ¬ (S₀ ∪ J.biUnion id ⊆ b ∧ Disjoint V₀ b) :=
        fun h => hSV ⟨subset_union_left.trans h.1, h.2⟩
      simp [hnot2]
  have h1 : ((Kset.filter fun b => S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) =
      ∑ b ∈ Kset, (if S₀ ⊆ b ∧ Disjoint V₀ b ∧ ∀ e ∈ P, ¬ (e ⊆ b) then (1 : ℤ) else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h1, sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Helper: for any `S` with `S.card < k` and `v ∉ S`, the number of blocks in `S(k - 1, k, 2 * k)`
containing `S` and avoiding `v` is `1 / (k + 1)` of the all-`k`-subsets count (when `S.card + 1 < k`). -/
private lemma steiner_avoid_one_ratio {k : ℕ} (hk : 0 < k)
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B)
    {S : Finset (Fin (2 * k))} {v : Fin (2 * k)} (hvS : v ∉ S) (hSlt : S.card + 1 < k) :
    ((B.filter fun b => S ⊆ b ∧ Disjoint {v} b).card : ℤ) * (k + 1 : ℤ) =
    (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
      fun b => S ⊆ b ∧ Disjoint {v} b).card : ℤ) := by
  have hsplitB : (B.filter fun b => S ⊆ b ∧ Disjoint {v} b).card +
      (B.filter (insert v S ⊆ ·)).card = (B.filter (S ⊆ ·)).card := by
    have hunion : B.filter (S ⊆ ·) = (B.filter fun b => S ⊆ b ∧ Disjoint {v} b) ∪
        B.filter (insert v S ⊆ ·) := by
      ext b; simp only [mem_union, mem_filter, disjoint_singleton_left, insert_subset_iff]
      tauto
    have hdisj : Disjoint (B.filter fun b => S ⊆ b ∧ Disjoint {v} b) (B.filter (insert v S ⊆ ·)) := by
      rw [disjoint_left]; intro b h1 h2
      exact (disjoint_singleton_left.mp (mem_filter.mp h1).2.2) ((mem_filter.mp h2).2 (mem_insert_self v S))
    rw [hunion, card_union_of_disjoint hdisj]
  let Kset := (univ : Finset (Fin (2 * k))).powersetCard k
  have hsplitK : (Kset.filter fun b => S ⊆ b ∧ Disjoint {v} b).card +
      (Kset.filter (insert v S ⊆ ·)).card = (Kset.filter (S ⊆ ·)).card := by
    have hunion : Kset.filter (S ⊆ ·) = (Kset.filter fun b => S ⊆ b ∧ Disjoint {v} b) ∪
        Kset.filter (insert v S ⊆ ·) := by
      ext b; simp only [mem_union, mem_filter, disjoint_singleton_left, insert_subset_iff]; tauto
    have hdisj : Disjoint (Kset.filter fun b => S ⊆ b ∧ Disjoint {v} b) (Kset.filter (insert v S ⊆ ·)) := by
      rw [disjoint_left]; intro b h1 h2
      exact (disjoint_singleton_left.mp (mem_filter.mp h1).2.2) ((mem_filter.mp h2).2 (mem_insert_self v S))
    rw [hunion, card_union_of_disjoint hdisj]
  have hKcard : ∀ T : Finset (Fin (2 * k)), T.card ≤ k →
      (Kset.filter (T ⊆ ·)).card = (2 * k - T.card).choose (k - T.card) := by
    intro T hT
    have h2k : (2 * k - T.card).choose (k - T.card) =
        ((univ \ T).powersetCard (k - T.card)).card := by
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
    rw [h2k]
    refine card_nbij (fun b => b \ T) (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun A hA => ?_)
    · simp only [Kset, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hb
      exact mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ b) subset_rfl,
        by rw [card_sdiff_of_subset hb.2, hb.1]⟩)
    · simp only [mem_coe, mem_filter] at hb₁ hb₂
      have heq' : b₁ \ T = b₂ \ T := heq
      rw [← union_sdiff_of_subset hb₁.2, ← union_sdiff_of_subset hb₂.2, heq']
    · obtain ⟨hAsub, hAc⟩ := mem_powersetCard.mp (mem_coe.mp hA)
      have hdisj : Disjoint T A := disjoint_sdiff.mono_right hAsub
      refine ⟨T ∪ A, mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_left⟩),
        union_sdiff_cancel_left hdisj⟩
      rw [card_union_of_disjoint hdisj, hAc]; omega
  have hr1 := steiner_card_containing_double hk hB S (by omega)
  have hr2 := steiner_card_containing_double hk hB (insert v S) (by rw [card_insert_of_notMem hvS]; omega)
  rw [← hKcard S (by omega)] at hr1
  rw [← hKcard (insert v S) (by rw [card_insert_of_notMem hvS]; omega)] at hr2
  have hnat : (B.filter fun b => S ⊆ b ∧ Disjoint {v} b).card * (k + 1) =
      (Kset.filter fun b => S ⊆ b ∧ Disjoint {v} b).card := by
    have : ((B.filter fun b => S ⊆ b ∧ Disjoint {v} b).card + (B.filter (insert v S ⊆ ·)).card) * (k + 1) =
        (Kset.filter fun b => S ⊆ b ∧ Disjoint {v} b).card + (Kset.filter (insert v S ⊆ ·)).card := by
      rw [hsplitB, hr1, ← hsplitK]
    rw [add_mul, hr2] at this
    omega
  exact_mod_cast hnat

/-- **Involution Exclusion for ALL `4 ∣ k` (`k ≥ 4`)** (Pure-Kernel Lean 4 Proof):
Whenever `4 ∣ k` and `k ≥ 4` (in particular `k = 16`), NO non-identity involution exists in
`AutColoring k c`, hence `Fintype.card (AutColoring k c)` is **ODD**! -/
theorem autColoring_odd_order_of_four_dvd {k : ℕ} (hk : 4 ≤ k) (h4 : 4 ∣ k)
    {c : KSub (2 * k) k → Fin (k + 1)} (hc : IsAdmissible k c) :
    Odd (Fintype.card (AutColoring k c)) := by
  rw [Nat.odd_iff]
  by_contra heven
  have h2dvd : 2 ∣ Fintype.card (AutColoring k c) := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨τ, hτ_ord⟩ := exists_prime_orderOf_dvd_card (G := AutColoring k c) 2 h2dvd
  have hτ1_ord : orderOf τ.1 = 2 := by rwa [Subgroup.orderOf_coe]
  have hτ_sq : τ.1 * τ.1 = 1 := by
    have := pow_orderOf_eq_one τ.1
    rwa [hτ1_ord, sq] at this
  have hτ_inv : ∀ x, τ.1 (τ.1 x) = x := fun x => by
    have := Equiv.Perm.congr_fun hτ_sq x
    simpa using this
  obtain ⟨t, ht⟩ := h4
  set m := 2 * t
  have hkm : k = 2 * m := by omega
  have hm_even : Even m := ⟨t, by omega⟩
  have hm_ge2 : 2 ≤ m := by omega
  have hkeven : Even k := ⟨m, by omega⟩
  have hdecomp := prime_order_cycle_decomp Nat.prime_two hτ1_ord
  set P := cycleOrbits τ.1 2
  set F := fixFinset τ.1
  have hPdisj : (P : Set (Finset (Fin (2 * k)))).PairwiseDisjoint id :=
    cycleOrbits_pairwiseDisjoint hτ1_ord (by decide)
  have hP2 : ∀ e ∈ P, e.card = 2 := by
    intro e he
    simp only [P, cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨x, hmove, rfl⟩ := he
    exact orbitSet_card_eq Nat.prime_two hτ1_ord hmove
  have hP_pair : ∀ e ∈ P, ∀ x ∈ e, τ.1 x ∈ e ∧ τ.1 x ≠ x := by
    intro e he x hx
    simp only [P, cycleOrbits, mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨z, hmove, rfl⟩ := he
    have hmem : τ.1 x ∈ orbitSet τ.1 2 z := by
      rw [← orbitSet_map_eq hτ1_ord (by decide) z]
      exact mem_map.mpr ⟨x, hx, rfl⟩
    have hne : τ.1 x ≠ x := by
      intro hfix
      have h1 : x ∈ (cycleOrbits τ.1 2).biUnion id :=
        mem_biUnion.mpr ⟨orbitSet τ.1 2 z, mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ z, hmove⟩, rfl⟩, hx⟩
      rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff] at h1
      exact h1.2 (mem_fixFinset.mpr hfix)
    exact ⟨hmem, hne⟩
  have hPc_pos : 1 ≤ P.card := by
    by_contra h0
    have hP0 : P.card = 0 := by omega
    have hfeq : F.card = 2 * k := by rw [hP0, zero_mul, zero_add] at hdecomp; exact hdecomp
    have hFuniv : F = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfeq)
    have h1 : τ.1 = 1 := Equiv.ext fun x =>
      mem_fixFinset.mp (show x ∈ F by rw [hFuniv]; exact mem_univ x)
    rw [h1, orderOf_one] at hτ1_ord; omega
  -- Step 1: Conjugacy kills f ≥ 4!
  have hf_le2 : F.card ≤ 2 := by
    by_contra hgt
    have hf4 : 4 ≤ F.card := by
      -- Since P.card * 2 + F.card = 2 * k, F.card is even!
      omega
    let a := min P.card (m - 1)
    let b := k - 1 - 2 * a
    have ha_leP : a ≤ P.card := min_le_left P.card (m - 1)
    have ha_lem : a ≤ m - 1 := min_le_right P.card (m - 1)
    have ha1 : 1 ≤ a := le_min hPc_pos (by omega)
    have hb1 : 1 ≤ b := by change 1 ≤ k - 1 - 2 * a; omega
    have hle1 : b + 2 ≤ F.card := by
      by_cases h : P.card ≤ m - 1
      · have hae : a = P.card := min_eq_left h
        change k - 1 - 2 * a + 2 ≤ F.card
        omega
      · have hae : a = m - 1 := min_eq_right (by omega)
        change k - 1 - 2 * a + 2 ≤ F.card
        omega
    have huniq := conjugacy_unique_inv_decomp (by omega) hc τ Nat.prime_two hτ1_ord
      (a₁ := a) (b₁ := b) (a₂ := a - 1) (b₂ := b + 2)
      ha_leP (by change k - 1 - 2 * a ≤ F.card; omega) (by change a * 2 + (k - 1 - 2 * a) = k - 1; omega)
      (by change a - 1 ≤ P.card; omega) hle1 (by change (a - 1) * 2 + (k - 1 - 2 * a + 2) = k - 1; omega)
    omega
  -- Step 2: Transversal inclusion-exclusion kills f = 2!
  have hf_eq0 : F.card = 0 := by
    by_contra hne0
    have hf2 : F.card = 2 := by omega
    have hPc : P.card = k - 1 := by omega
    obtain ⟨u, v, huv, hFeq⟩ := card_eq_two.mp hf2
    have huF : τ.1 u = u := mem_fixFinset.mp (show u ∈ F by rw [hFeq]; simp)
    have hvF : τ.1 v = v := mem_fixFinset.mp (show v ∈ F by rw [hFeq]; simp)
    -- By conjugacy on R = {u} ∪ (m - 1 pairs), σ fixes exactly 1 colour i!
    obtain ⟨R₀, -, hR₀map, hR₀c, hR₀f⟩ := exists_inv_subset_from Nat.prime_two hτ1_ord subset_rfl
      (a := m - 1) (b := 1) (by change m - 1 ≤ P.card; omega) (by change 1 ≤ F.card; omega)
    have hfix_col := conjugacy_fix_card (by omega) hc τ (by omega) hR₀map
    have hfix_col1 : (fixFinset (colorPermHom (by omega) hc τ)).card = 1 := by
      have hout : ((univ \ R₀).filter fun x => τ.1 x = x).card + (R₀ ∩ F).card = F.card := by
        have heq : (univ \ R₀).filter (fun x => τ.1 x = x) = F \ (R₀ ∩ F) := by
          ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_inter, F, fixFinset]; tauto
        rw [heq, card_sdiff_of_subset inter_subset_right]
        have := card_le_card (inter_subset_right (s₁ := R₀) (s₂ := F))
        omega
      rw [hR₀f, hf2] at hout
      omega
    obtain ⟨i, hi_eq⟩ := card_eq_one.mp hfix_col1
    have hi_fix : colorPermHom (by omega) hc τ i = i := mem_fixFinset.mp (by rw [hi_eq]; simp)
    have hinv_color_i : ∀ s : KSub (2 * k) k, s.val.map τ.1.toEmbedding = s.val → c s = i := by
      intro s hs
      have hspec := colorPermHom_spec (by omega) hc τ s
      have heq : permActKSub τ.1 s = s := Subtype.ext hs
      rw [heq] at hspec
      have hmem : c s ∈ fixFinset (colorPermHom (by omega) hc τ) := mem_fixFinset.mpr hspec.symm
      rw [hi_eq, mem_singleton] at hmem
      exact hmem
    let B := colorClass k c i
    have hB : IsSteiner (k - 1) k (2 * k) B := colorClass_isSteiner (by omega) hc i
    have hτB : τ.1 ∈ AutSteiner B := colorClass_mem_autSteiner_of_fix (by omega) hc τ i hi_fix
    -- Zero transversals in B containing u, avoiding v, containing no full pair!
    have hT0 : (B.filter fun b => ({u} : Finset (Fin (2 * k))) ⊆ b ∧ Disjoint {v} b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨hbB, hu_sub, hv_disj, hno_pair⟩ := mem_filter.mp hb
      have hub : u ∈ b := hu_sub (mem_singleton_self u)
      have hvb : v ∉ b := disjoint_singleton_left.mp hv_disj
      -- b has size k, contains u, avoids v, and contains at most 1 element from each of the k-1 pairs P,
      -- so it contains EXACTLY 1 element from each pair e ∈ P!
      have hexact1 : ∀ e ∈ P, (b ∩ e).card = 1 := by
        have hle1 : ∀ e ∈ P, (b ∩ e).card ≤ 1 := by
          intro e he
          by_contra hgt
          have hge2 : 2 ≤ (b ∩ e).card := by omega
          have heq : b ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by rw [hP2 e he]; exact hge2)
          exact hno_pair e he (heq ▸ inter_subset_left)
        have hsum : ∑ e ∈ P, (b ∩ e).card = k - 1 := by
          have hunion : b \ {u} = P.biUnion (fun e => b ∩ e) := by
            ext x
            simp only [mem_sdiff, mem_singleton, mem_biUnion, mem_inter]
            constructor
            · rintro ⟨hxb, hxu⟩
              have hnotF : x ∉ F := by rw [hFeq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxu, fun h => hvb (h ▸ hxb)⟩
              have hmemP : x ∈ P.biUnion id := by
                rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]
                exact ⟨mem_univ x, hnotF⟩
              obtain ⟨e, heP, hxe⟩ := mem_biUnion.mp hmemP
              exact ⟨e, heP, hxb, hxe⟩
            · rintro ⟨e, heP, hxb, hxe⟩
              refine ⟨hxb, fun hxu => ?_⟩
              have hmemP : x ∈ P.biUnion id := mem_biUnion.mpr ⟨e, heP, hxe⟩
              rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff] at hmemP
              exact hmemP.2 (hxu ▸ (show u ∈ F by rw [hFeq]; simp))
          have hdisj_bi : (P : Set (Finset (Fin (2 * k)))).PairwiseDisjoint (fun e => b ∩ e) :=
            fun e₁ he₁ e₂ he₂ hne => (hPdisj he₁ he₂ hne).mono inter_subset_right inter_subset_right
          have hc1 : (b \ {u}).card = k - 1 := by rw [card_sdiff_of_subset hu_sub, hB.1 b hbB, card_singleton]
          rw [← hc1, hunion, card_biUnion hdisj_bi]
        intro e he
        by_contra hne1
        have h0 : (b ∩ e).card = 0 := by have := hle1 e he; omega
        have hlt : ∑ e' ∈ P, (b ∩ e').card < P.card := by
          calc ∑ e' ∈ P, (b ∩ e').card
              = (b ∩ e).card + ∑ e' ∈ P.erase e, (b ∩ e').card := (add_sum_erase P _ he).symm
            _ = ∑ e' ∈ P.erase e, (b ∩ e').card := by rw [h0, zero_add]
            _ ≤ ∑ _e' ∈ P.erase e, 1 := sum_le_sum fun e' he' => hle1 e' (mem_of_mem_erase he')
            _ = (P.erase e).card := by rw [sum_const, smul_eq_mul, mul_one]
            _ = P.card - 1 := card_erase_of_mem he
            _ < P.card := by omega
        omega
      -- Now b' = (b.map τ.1)ᶜ is ALSO in B (by complement closure + τB!), and equals insert v (b.erase u)!
      have hb'_mem : (b.map τ.1.toEmbedding)ᶜ ∈ B :=
        (steiner_complement_closed (by omega) hkeven hB _).mp ((hτB b).mpr hbB)
      have hb'_eq : (b.map τ.1.toEmbedding)ᶜ = insert v (b.erase u) := by
        ext x
        simp only [mem_compl, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_erase]
        by_cases hxu : x = u
        · rw [hxu]
          have hexu : ∃ a ∈ b, τ.1 a = u := ⟨u, hub, huF⟩
          simp [hexu, huv]
        · by_cases hxv : x = v
          · rw [hxv]
            have hnexv : ¬ ∃ a ∈ b, τ.1 a = v := by
              rintro ⟨a, hab, hτa⟩
              have hav : a = v := τ.1.injective (hτa.trans hvF.symm)
              exact hvb (hav ▸ hab)
            simp [hnexv]
          · -- x lies in some pair e ∈ P, and τ.1 x is the OTHER element of e!
            have hx_notF : x ∉ F := by rw [hFeq]; simp [hxu, hxv]
            have hxP : x ∈ P.biUnion id := by
              rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]; exact ⟨mem_univ x, hx_notF⟩
            obtain ⟨e, heP, hxe⟩ := mem_biUnion.mp hxP
            obtain ⟨hτxe, hτxne⟩ := hP_pair e heP x hxe
            have he_eq : e = {x, τ.1 x} := (eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
              (by rw [card_pair hτxne.symm, hP2 e heP])).symm
            have h1 := hexact1 e heP
            rw [he_eq] at h1
            have hxiff : τ.1 x ∉ b ↔ x ∈ b := by
              by_cases hxb : x ∈ b <;> by_cases hτxb : τ.1 x ∈ b
              · have hcap2 : b ∩ {x, τ.1 x} = {x, τ.1 x} := by
                  ext z; simp only [mem_inter, mem_insert, mem_singleton]
                  exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
                rw [hcap2, card_pair hτxne.symm] at h1; omega
              · simp [hxb, hτxb]
              · simp [hxb, hτxb]
              · have hcap0 : b ∩ {x, τ.1 x} = ∅ := by
                  ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
                  rintro ⟨hzb, rfl | rfl⟩
                  · exact hxb hzb
                  · exact hτxb hzb
                rw [hcap0, card_empty] at h1; omega
            have hex_iff : (¬ ∃ a ∈ b, τ.1 a = x) ↔ τ.1 x ∉ b := by
              constructor
              · intro h hτxb; exact h ⟨τ.1 x, hτxb, hτ_inv x⟩
              · rintro h ⟨a, hab, rfl⟩; rw [hτ_inv] at h; exact h hab
            simp only [hxv, false_or]
            exact (hex_iff.trans hxiff).trans (and_iff_right hxu).symm
      have hb_ne : b ≠ (b.map τ.1.toEmbedding)ᶜ := by
        intro h; have : v ∈ (b.map τ.1.toEmbedding)ᶜ := by rw [hb'_eq]; simp
        exact hvb (h ▸ this)
      have hinter : k - 1 ≤ (b ∩ (b.map τ.1.toEmbedding)ᶜ).card := by
        have hsub : b.erase u ⊆ b ∩ (b.map τ.1.toEmbedding)ᶜ := by
          rw [hb'_eq]; intro z hz; exact mem_inter.mpr ⟨mem_of_mem_erase hz, mem_insert_of_mem hz⟩
        have hc := card_le_card hsub
        rwa [card_erase_of_mem hub, hB.1 b hbB] at hc
      exact hb_ne (steiner_eq_of_inter_card_ge hB hbB hb'_mem hinter)
    -- Apply inclusion-exclusion to B and all k-subsets!
    have hdisj_uP : Disjoint ({u} : Finset (Fin (2 * k))) (P.biUnion id) := by
      rw [disjoint_singleton_left, cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]
      intro h; exact h.2 (show u ∈ F by rw [hFeq]; simp)
    have hdisj_vP : Disjoint ({v} : Finset (Fin (2 * k))) (P.biUnion id) := by
      rw [disjoint_singleton_left, cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]
      intro h; exact h.2 (show v ∈ F by rw [hFeq]; simp)
    have hie_B := invol_transversal_ie (by omega) hB P hPdisj hP2 {u} {v} (disjoint_singleton.mpr huv) hdisj_uP hdisj_vP
    have hie_K := all_ksub_transversal_ie (k := k) P {u} {v}
    rw [hT0] at hie_B
    -- All-k-subsets transversal count is 2^(k - 1) (at least 1, in fact > 0)!
    have hall_pos : 0 < (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
        fun b => ({u} : Finset (Fin (2 * k))) ⊆ b ∧ Disjoint {v} b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) := by
      -- Exhibit one transversal: {u} plus one chosen element from each pair e ∈ P!
      have hex_pt : ∀ e ∈ P, ∃ x, x ∈ e := fun e he => card_pos.mp (by rw [hP2 e he]; decide)
      let pick : Finset (Fin (2 * k)) → Fin (2 * k) := fun e =>
        if h : e.Nonempty then h.choose else u
      let tr := insert u (P.image pick)
      have hpick_mem : ∀ e ∈ P, pick e ∈ e := fun e he => by
        have hne : e.Nonempty := card_pos.mp (by rw [hP2 e he]; decide)
        simpa only [pick, hne, ↓reduceDIte] using hne.choose_spec
      have hpick_inj : Set.InjOn pick P := by
        intro e₁ he₁ e₂ he₂ heq
        by_contra hne
        exact disjoint_left.mp (hPdisj he₁ he₂ hne) (hpick_mem e₁ he₁) (heq ▸ hpick_mem e₂ he₂)
      have hu_not_img : u ∉ P.image pick := by
        intro h; obtain ⟨e, heP, heq⟩ := mem_image.mp h
        exact disjoint_left.mp hdisj_uP (mem_singleton_self u) (mem_biUnion.mpr ⟨e, heP, heq ▸ hpick_mem e heP⟩)
      have htr_mem : tr ∈ ((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
          fun b => ({u} : Finset (Fin (2 * k))) ⊆ b ∧ Disjoint {v} b ∧ ∀ e ∈ P, ¬ (e ⊆ b)) := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_, ?_, ?_⟩
        · rw [card_insert_of_notMem hu_not_img, card_image_of_injOn hpick_inj, hPc]; omega
        · exact singleton_subset_iff.mpr (mem_insert_self u _)
        · rw [disjoint_singleton_left, mem_insert, not_or]
          refine ⟨huv.symm, fun h => ?_⟩
          obtain ⟨e, heP, heq⟩ := mem_image.mp h
          exact disjoint_left.mp hdisj_vP (mem_singleton_self v) (mem_biUnion.mpr ⟨e, heP, heq ▸ hpick_mem e heP⟩)
        · intro e heP hesub
          -- e has size 2, pick e ∈ e, pick the OTHER element y ∈ e \ {pick e}
          have hsdiff : (e.erase (pick e)).card = 1 := by rw [card_erase_of_mem (hpick_mem e heP), hP2 e heP]
          obtain ⟨y, hy_eq⟩ := card_eq_one.mp hsdiff
          have hye : y ∈ e.erase (pick e) := by rw [hy_eq]; exact mem_singleton_self y
          have hy_ne_p : y ≠ pick e := (mem_erase.mp hye).1
          have hy_tr : y ∈ tr := hesub (mem_of_mem_erase hye)
          rcases mem_insert.mp hy_tr with rfl | hyimg
          · exact disjoint_left.mp hdisj_uP (mem_singleton_self y) (mem_biUnion.mpr ⟨e, heP, mem_of_mem_erase hye⟩)
          · obtain ⟨e', he'P, heq⟩ := mem_image.mp hyimg
            by_cases hee' : e = e'
            · exact hy_ne_p (hee' ▸ heq.symm)
            · exact disjoint_left.mp (hPdisj heP he'P hee') (mem_of_mem_erase hye) (heq ▸ hpick_mem e' he'P)
      exact_mod_cast card_pos.mpr ⟨tr, htr_mem⟩
    -- Subtract hie_K from (k + 1) * hie_B: every term |J| ≠ m - 1 cancels or vanishes,
    -- and at |J| = m - 1 (ODD, since m is even!) the B-term is 0 while K-term is k ≥ 1!
    have hdiff_sum : (0 : ℤ) -
        (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
          fun b => ({u} : Finset (Fin (2 * k))) ⊆ b ∧ Disjoint {v} b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) =
        ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
          (((B.filter fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ) * (k + 1 : ℤ) -
           (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
             fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ)) := by
      have h1 : (0 : ℤ) = ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
          (((B.filter fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ) * (k + 1 : ℤ)) := by
        have := congrArg (· * (k + 1 : ℤ)) hie_B
        simp only [Nat.cast_zero, zero_mul, sum_mul] at this
        rw [this]
        refine sum_congr rfl fun J _ => by ring
      rw [h1, hie_K, ← sum_sub_distrib]
      refine sum_congr rfl fun J _ => by ring
    have hterm_le : ∀ J ∈ P.powerset,
        0 ≤ (-1 : ℤ) ^ J.card *
          (((B.filter fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ) * (k + 1 : ℤ) -
           (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
             fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ)) := by
      intro J hJ
      have hJP : J ⊆ P := mem_powerset.mp hJ
      have hSJ_card : ({u} ∪ J.biUnion id).card = 1 + 2 * J.card := by
        have hd : Disjoint ({u} : Finset (Fin (2 * k))) (J.biUnion id) :=
          hdisj_uP.mono_right (biUnion_subset_biUnion_of_subset_left id hJP)
        rw [card_union_of_disjoint hd, card_singleton, card_biUnion (hPdisj.subset hJP)]
        have hpt : ∀ e ∈ J, e.card = 2 := fun e he => hP2 e (hJP he)
        simp only [id]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
      have hv_not : v ∉ ({u} ∪ J.biUnion id : Finset (Fin (2 * k))) := by
        simp only [mem_union, mem_singleton, not_or]
        exact ⟨huv.symm, fun h => disjoint_left.mp hdisj_vP (mem_singleton_self v)
          (biUnion_subset_biUnion_of_subset_left id hJP h)⟩
      by_cases hlt : J.card < m - 1
      · have hr := steiner_avoid_one_ratio (by omega) hB hv_not (by omega)
        rw [hr, sub_self, mul_zero]
      · by_cases heq : J.card = m - 1
        · -- At J.card = m - 1 (ODD since m is even!): (-1)^(m-1) = -1, and B-count = 0!
          have hB0 : (B.filter fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro b hb
            obtain ⟨hbB, hSJb, hvdisj⟩ := mem_filter.mp hb
            -- {u} ∪ J.biUnion id ∪ {v} is τ.1-invariant of size k, hence has colour i, so lies in B!
            let b_inv := insert v ({u} ∪ J.biUnion id)
            have hb_inv_c : b_inv.card = k := by rw [card_insert_of_notMem hv_not, hSJ_card]; omega
            have hb_inv_map : b_inv.map τ.1.toEmbedding = b_inv := by
              ext y
              simp only [b_inv, mem_map, mem_insert, mem_union, mem_singleton, mem_biUnion, id, Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨x, hxv | hxu | ⟨e, heJ, hxe⟩, rfl⟩
                · exact Or.inl (hxv ▸ hvF)
                · exact Or.inr (Or.inl (hxu ▸ huF))
                · exact Or.inr (Or.inr ⟨e, heJ, (hP_pair e (hJP heJ) x hxe).1⟩)
              · rintro (hyv | hyu | ⟨e, heJ, hye⟩)
                · exact ⟨v, Or.inl rfl, hyv ▸ hvF⟩
                · exact ⟨u, Or.inr (Or.inl rfl), hyu ▸ huF⟩
                · exact ⟨τ.1 y, Or.inr (Or.inr ⟨e, heJ, (hP_pair e (hJP heJ) y hye).1⟩), hτ_inv y⟩
            have hb_inv_B : b_inv ∈ B :=
              mem_colorClass_iff.mpr ⟨hb_inv_c, hinv_color_i ⟨b_inv, hb_inv_c⟩ hb_inv_map⟩
            have hinter : k - 1 ≤ (b ∩ b_inv).card := by
              have hsub : ({u} ∪ J.biUnion id) ⊆ b ∩ b_inv :=
                subset_inter hSJb (subset_insert v _)
              have hc := card_le_card hsub; omega
            have hbeq := steiner_eq_of_inter_card_ge hB hbB hb_inv_B hinter
            exact disjoint_singleton_left.mp hvdisj (hbeq ▸ mem_insert_self v _)
          have hpow_neg : (-1 : ℤ) ^ J.card = -1 := by
            rw [heq]; obtain ⟨t', ht'⟩ := hm_even
            have : m - 1 = 2 * (t' - 1) + 1 := by omega
            rw [this, pow_add, pow_mul]; norm_num
          rw [hB0, hpow_neg]
          have hsimp : (-1 : ℤ) * ((0 : ℕ) * (k + 1 : ℤ) -
              (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
                fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ)) =
              (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
                fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ) := by
            simp only [Nat.cast_zero, zero_mul, zero_sub]; ring
          rw [hsimp]
          exact Nat.cast_nonneg _
        · -- J.card ≥ m => |S_J| = 1 + 2 * J.card ≥ k + 1 > k => BOTH counts are 0!
          have hB0 : (B.filter fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro b hb
            have hle := card_le_card (mem_filter.mp hb).2.1
            rw [hB.1 b (mem_filter.mp hb).1, hSJ_card] at hle; omega
          have hK0 : (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
              fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card) = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro b hb
            have hle := card_le_card (mem_filter.mp hb).2.1
            rw [(mem_powersetCard.mp (mem_filter.mp hb).1).2, hSJ_card] at hle; omega
          rw [hB0, hK0]; simp
    have hsum_nonneg : 0 ≤ ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
        (((B.filter fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ) * (k + 1 : ℤ) -
         (((univ : Finset (Fin (2 * k))).powersetCard k |>.filter
           fun b => {u} ∪ J.biUnion id ⊆ b ∧ Disjoint {v} b).card : ℤ)) :=
      sum_nonneg hterm_le
    linarith
  -- Step 3: f = 0 (fixed-point-free involution, P.card = k = 2 * m, m even)!
  have hPc : P.card = k := by omega
  -- First show τ fixes EVERY colour i (via transversal IE: (k + 1)*(T_i - U_i) = 2^k - C(k, m) > 0 => T_i ≥ 1)!
  have hfix_all_col : ∀ i : Fin (k + 1), colorPermHom (by omega) hc τ i = i := by
    intro i
    let B := colorClass k c i
    have hB : IsSteiner (k - 1) k (2 * k) B := colorClass_isSteiner (by omega) hc i
    have hie_B := invol_transversal_ie (by omega) hB P hPdisj hP2 ∅ ∅ (disjoint_empty_left _)
      (disjoint_empty_left _) (disjoint_empty_left _)
    have hie_K := all_ksub_transversal_ie (k := k) P ∅ ∅
    -- Compare (k + 1) * T_i and T_all (number of all k-transversals of P, which equals 2^k)!
    -- Actually, we only need: T_i - U_i > 0, i.e., (k + 1) * (T_i - U_i) = T_all - C(k, m) > 0!
    -- Even simpler: compute T_all - C(k, m) ≥ 1 directly by counting!
    let Kset := (univ : Finset (Fin (2 * k))).powersetCard k
    let U_i := (P.powersetCard m).filter (fun J => J.biUnion id ∈ B)
    have hT_all_gt : (k.choose m : ℤ) < ((Kset.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) := by
      -- Transversals of P are in bijection with (P → Bool) of size 2^k, and 2^k > C(k, m)!
      have hcard_tr : (Kset.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card = 2 ^ k := by
        -- Each pair e ∈ P has 2 elements; choose a canonical pair ordering via Finset.min' / max'
        let f_map : Finset (Finset (Fin (2 * k))) → Finset (Fin (2 * k)) := fun A =>
          P.image fun e =>
            if h : e.Nonempty then (if e ∈ A then e.min' h else e.max' h) else ⟨0, by omega⟩
        have hf_elem : ∀ (A : Finset (Finset (Fin (2 * k)))) e (_he : e ∈ P),
            (if h : e.Nonempty then (if e ∈ A then e.min' h else e.max' h) else ⟨0, by omega⟩) ∈ e := by
          intro A e he
          have hne : e.Nonempty := card_pos.mp (by rw [hP2 e he]; decide)
          simp only [hne, ↓reduceDIte]
          split_ifs
          · exact min'_mem e hne
          · exact max'_mem e hne
        have hmin_ne_max : ∀ e ∈ P, ∀ hne : e.Nonempty, e.min' hne ≠ e.max' hne := by
          intro e he hne heq
          have h1 : ∀ x ∈ e, x = e.min' hne := fun x hx =>
            le_antisymm ((le_max' e x hx).trans (le_of_eq heq.symm)) (min'_le e x hx)
          have hsub : e ⊆ {e.min' hne} := fun x hx => mem_singleton.mpr (h1 x hx)
          have := card_le_card hsub; rw [card_singleton, hP2 e he] at this; omega
        have hcard_pow : P.powerset.card = 2 ^ k := by rw [card_powerset, hPc]
        rw [← hcard_pow]
        symm
        refine card_nbij f_map (fun A hA => ?_) (fun A₁ hA₁ A₂ hA₂ heq => ?_) (fun b hb => ?_)
        · have hAP : A ⊆ P := mem_powerset.mp (mem_coe.mp hA)
          have hinj : Set.InjOn (fun e => if h : e.Nonempty then (if e ∈ A then e.min' h else e.max' h) else ⟨0, by omega⟩) P := by
            intro e₁ he₁ e₂ he₂ heq
            by_contra hne
            have h2 := hf_elem A e₂ he₂
            dsimp only at heq
            rw [← heq] at h2
            exact disjoint_left.mp (hPdisj he₁ he₂ hne) (hf_elem A e₁ he₁) h2
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            empty_subset _, disjoint_empty_left _, fun e heP hesub => ?_⟩)
          · rw [card_image_of_injOn hinj, hPc]
          · have hne : e.Nonempty := card_pos.mp (by rw [hP2 e heP]; decide)
            let chosen := if e ∈ A then e.min' hne else e.max' hne
            let other := if e ∈ A then e.max' hne else e.min' hne
            have hother_in : other ∈ e := by simp only [other]; split_ifs; exact max'_mem e hne; exact min'_mem e hne
            have hother_ne : other ≠ chosen := by
              simp only [other, chosen]; split_ifs
              · exact (hmin_ne_max e heP hne).symm
              · exact hmin_ne_max e heP hne
            have hmem_img : other ∈ f_map A := hesub hother_in
            obtain ⟨e', he'P, heq'⟩ := mem_image.mp hmem_img
            by_cases hee' : e = e'
            · subst hee'; simp only [hne, ↓reduceDIte] at heq'; exact hother_ne heq'.symm
            · exact disjoint_left.mp (hPdisj heP he'P hee') hother_in (heq' ▸ hf_elem A e' he'P)
        · have hA₁P : A₁ ⊆ P := mem_powerset.mp (mem_coe.mp hA₁)
          have hA₂P : A₂ ⊆ P := mem_powerset.mp (mem_coe.mp hA₂)
          ext e
          constructor <;> intro he
          · have heP : e ∈ P := hA₁P he
            have hne : e.Nonempty := card_pos.mp (by rw [hP2 e heP]; decide)
            have hmin_in : e.min' hne ∈ f_map A₁ :=
              mem_image.mpr ⟨e, heP, by simp [hne, he]⟩
            have hmin_in2 : e.min' hne ∈ f_map A₂ := heq ▸ hmin_in
            obtain ⟨e', he'P, heq'⟩ := mem_image.mp hmin_in2
            have hee' : e = e' := by
              by_contra hne'
              exact disjoint_left.mp (hPdisj heP he'P hne') (min'_mem e hne) (heq' ▸ hf_elem A₂ e' he'P)
            subst hee'
            simp only [hne, ↓reduceDIte] at heq'
            by_contra hnot
            simp only [hnot, ↓reduceIte] at heq'
            exact hmin_ne_max e heP hne heq'.symm
          · have heP : e ∈ P := hA₂P he
            have hne : e.Nonempty := card_pos.mp (by rw [hP2 e heP]; decide)
            have hmin_in : e.min' hne ∈ f_map A₂ :=
              mem_image.mpr ⟨e, heP, by simp [hne, he]⟩
            have hmin_in1 : e.min' hne ∈ f_map A₁ := heq.symm ▸ hmin_in
            obtain ⟨e', he'P, heq'⟩ := mem_image.mp hmin_in1
            have hee' : e = e' := by
              by_contra hne'
              exact disjoint_left.mp (hPdisj heP he'P hne') (min'_mem e hne) (heq' ▸ hf_elem A₁ e' he'P)
            subst hee'
            simp only [hne, ↓reduceDIte] at heq'
            by_contra hnot
            simp only [hnot, ↓reduceIte] at heq'
            exact hmin_ne_max e heP hne heq'.symm
        · simp only [Kset, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and,
            empty_subset, disjoint_empty_left] at hb
          obtain ⟨hbc, hno⟩ := hb
          -- b hits every pair e ∈ P in exactly 1 element!
          have hex1 : ∀ e ∈ P, (b ∩ e).card = 1 := by
            have hle1 : ∀ e ∈ P, (b ∩ e).card ≤ 1 := by
              intro e he; by_contra hgt
              have heq : b ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by rw [hP2 e he]; omega)
              exact hno e he (heq ▸ inter_subset_left)
            have hsum : ∑ e ∈ P, (b ∩ e).card = k := by
              have hunion : b = P.biUnion (fun e => b ∩ e) := by
                ext x; simp only [mem_biUnion, mem_inter]
                constructor
                · intro hxb
                  have hxP : x ∈ P.biUnion id := by
                    rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]
                    exact ⟨mem_univ x, fun h => by have hpos : 0 < F.card := card_pos.mpr ⟨x, h⟩; omega⟩
                  obtain ⟨e, heP, hxe⟩ := mem_biUnion.mp hxP
                  exact ⟨e, heP, hxb, hxe⟩
                · rintro ⟨_, _, hxb, _⟩; exact hxb
              have hd : (P : Set (Finset (Fin (2 * k)))).PairwiseDisjoint (fun e => b ∩ e) :=
                fun e₁ he₁ e₂ he₂ hne => (hPdisj he₁ he₂ hne).mono inter_subset_right inter_subset_right
              rw [← card_biUnion hd, ← hunion, hbc]
            intro e he; by_contra hne1
            have h0 : (b ∩ e).card = 0 := by have := hle1 e he; omega
            have hlt : ∑ e' ∈ P, (b ∩ e').card < P.card := by
              calc ∑ e' ∈ P, (b ∩ e').card
                  = (b ∩ e).card + ∑ e' ∈ P.erase e, (b ∩ e').card := (add_sum_erase P _ he).symm
                _ = ∑ e' ∈ P.erase e, (b ∩ e').card := by rw [h0, zero_add]
                _ ≤ ∑ _e' ∈ P.erase e, 1 := sum_le_sum fun e' he' => hle1 e' (mem_of_mem_erase he')
                _ = P.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem he]
                _ < P.card := by omega
            omega
          let A := P.filter fun e => ∃ h : e.Nonempty, e.min' h ∈ b
          refine ⟨A, mem_coe.mpr (mem_powerset.mpr (filter_subset _ _)), ?_⟩
          ext x
          simp only [f_map, mem_image]
          constructor
          · rintro ⟨e, heP, rfl⟩
            have hne : e.Nonempty := card_pos.mp (by rw [hP2 e heP]; decide)
            simp only [hne, ↓reduceDIte]
            have heA : e ∈ A ↔ e.min' hne ∈ b := by
              simp only [A, mem_filter, heP, true_and]
              exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hne, hm⟩⟩
            by_cases hmin : e.min' hne ∈ b
            · rw [ite_eq_left_iff.mpr (fun h => absurd (heA.mpr hmin) h)]; exact hmin
            · have hnotA : e ∉ A := mt heA.mp hmin
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnotA)]
              have h1 := hex1 e heP
              obtain ⟨y, hy⟩ := card_eq_one.mp h1
              have hyin : y ∈ b ∩ e := by rw [hy]; exact mem_singleton_self y
              have he_eq : e = {e.min' hne, e.max' hne} := (eq_of_subset_of_card_le
                (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact min'_mem e hne; exact max'_mem e hne)
                (by rw [card_pair (hmin_ne_max e heP hne), hP2 e heP])).symm
              have hye : y ∈ ({e.min' hne, e.max' hne} : Finset (Fin (2 * k))) := he_eq ▸ (mem_inter.mp hyin).2
              rcases mem_insert.mp hye with rfl | hy2
              · exact absurd (mem_inter.mp hyin).1 hmin
              · rw [mem_singleton.mp hy2] at hyin; exact (mem_inter.mp hyin).1
          · intro hxb
            have hxP : x ∈ P.biUnion id := by
              rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]
              exact ⟨mem_univ x, fun h => by have hpos : 0 < F.card := card_pos.mpr ⟨x, h⟩; omega⟩
            obtain ⟨e, heP, hxe⟩ := mem_biUnion.mp hxP
            have hne : e.Nonempty := card_pos.mp (by rw [hP2 e heP]; decide)
            refine ⟨e, heP, ?_⟩
            simp only [hne, ↓reduceDIte]
            have heA : e ∈ A ↔ e.min' hne ∈ b := by
              simp only [A, mem_filter, heP, true_and]
              exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hne, hm⟩⟩
            have he_eq : e = {e.min' hne, e.max' hne} := (eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact min'_mem e hne; exact max'_mem e hne)
              (by rw [card_pair (hmin_ne_max e heP hne), hP2 e heP])).symm
            have hx2 : x ∈ ({e.min' hne, e.max' hne} : Finset (Fin (2 * k))) := he_eq ▸ hxe
            rcases mem_insert.mp hx2 with rfl | hx_max
            · exact ite_eq_left_iff.mpr (fun h => absurd (heA.mpr hxb) h)
            · rw [mem_singleton.mp hx_max] at hxb ⊢
              have hmin_not : e.min' hne ∉ b := fun hmin => by
                have hsub : e ⊆ b := by
                  rw [he_eq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact hno e heP hsub
              have hnotA : e ∉ A := mt heA.mp hmin_not
              exact ite_eq_right_iff.mpr (fun h => absurd h hnotA)
      rw [hcard_tr]
      have hlt : k.choose m < 2 ^ k := by
        have hsum := Nat.sum_range_choose k
        have hm_in : m ∈ range (k + 1) := mem_range.mpr (by omega)
        have h0_in : 0 ∈ (range (k + 1)).erase m := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
        have h1 : k.choose m + k.choose 0 ≤ ∑ r ∈ range (k + 1), k.choose r := by
          rw [← add_sum_erase (range (k + 1)) _ hm_in]
          have : k.choose 0 ≤ ∑ r ∈ (range (k + 1)).erase m, k.choose r :=
            single_le_sum (fun _ _ => Nat.zero_le _) h0_in
          omega
        rw [hsum, Nat.choose_zero_right] at h1
        omega
      exact_mod_cast hlt
    -- Compare (k + 1) * T_i - T_all = (k + 1) * U_i - C(k, m)!
    have hdiff_ie : ((B.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) * (k + 1 : ℤ) -
        ((Kset.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) =
        ((U_i.card : ℤ) * (k + 1 : ℤ) - (k.choose m : ℤ)) := by
      have h1 : ((B.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) * (k + 1 : ℤ) -
          ((Kset.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) =
          ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
            (((B.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card : ℤ) * (k + 1 : ℤ) -
             ((Kset.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card : ℤ)) := by
        rw [hie_B, hie_K, sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun J _ => by ring
      rw [h1]
      -- Only J.card = m survives (all J.card < m cancel by steiner_card_containing_double; J.card > m are 0)!
      have hsplit : ∑ J ∈ P.powerset, (-1 : ℤ) ^ J.card *
            (((B.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card : ℤ) * (k + 1 : ℤ) -
             ((Kset.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card : ℤ)) =
          ∑ J ∈ P.powersetCard m,
            (((B.filter fun b => J.biUnion id ⊆ b).card : ℤ) * (k + 1 : ℤ) - 1) := by
        rw [← sum_subset (fun J hJ => mem_powerset.mpr (mem_powersetCard.mp hJ).1)]
        · refine sum_congr rfl fun J hJ => ?_
          obtain ⟨hJP, hJc⟩ := mem_powersetCard.mp hJ
          have hpow1 : (-1 : ℤ) ^ J.card = 1 := by
            rw [hJc]; obtain ⟨t', ht'⟩ := hm_even; rw [ht', ← two_mul, pow_mul]; norm_num
          have hJbi_c : (J.biUnion id).card = k := by
            rw [card_biUnion (hPdisj.subset hJP)]
            simp only [id]
            rw [sum_congr rfl (fun e he => hP2 e (hJP he)), sum_const, hJc, smul_eq_mul]; omega
          have hK1 : (Kset.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card = 1 := by
            have heq : Kset.filter (fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b) = {J.biUnion id} := by
              ext b; simp only [Kset, mem_filter, mem_powersetCard, subset_univ, true_and,
                empty_union, disjoint_empty_left, and_true, mem_singleton]
              constructor
              · rintro ⟨hbc, hsub⟩; exact (eq_of_subset_of_card_le hsub (by rw [hbc, hJbi_c])).symm
              · rintro rfl; exact ⟨hJbi_c, subset_rfl⟩
            rw [heq, card_singleton]
          rw [hpow1, one_mul, hK1]
          simp only [empty_union, disjoint_empty_left, and_true, Nat.cast_one]
        · intro J hJ hnot
          have hJP : J ⊆ P := mem_powerset.mp hJ
          have hJne : J.card ≠ m := fun h => hnot (mem_powersetCard.mpr ⟨hJP, h⟩)
          have hJbi_c : (J.biUnion id).card = 2 * J.card := by
            rw [card_biUnion (hPdisj.subset hJP)]
            simp only [id]
            rw [sum_congr rfl (fun e he => hP2 e (hJP he)), sum_const, smul_eq_mul, mul_comm]
          by_cases hlt : J.card < m
          · have hr := steiner_card_containing_double (by omega) hB (J.biUnion id) (by omega)
            have hKeq : (Kset.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card =
                (2 * k - (J.biUnion id).card).choose (k - (J.biUnion id).card) := by
              have h2k : (2 * k - (J.biUnion id).card).choose (k - (J.biUnion id).card) =
                  ((univ \ J.biUnion id).powersetCard (k - (J.biUnion id).card)).card := by
                rw [card_powersetCard, card_sdiff_of_subset (subset_univ (J.biUnion id)),
                    card_univ, Fintype.card_fin]
              rw [h2k]
              refine card_nbij (fun b => b \ J.biUnion id) (fun b hb => ?_)
                (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun A hA => ?_)
              · simp only [Kset, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and,
                  empty_union, disjoint_empty_left, and_true] at hb
                exact mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ b) subset_rfl,
                  by rw [card_sdiff_of_subset hb.2, hb.1]⟩)
              · simp only [mem_coe, mem_filter, empty_union, disjoint_empty_left, and_true] at hb₁ hb₂
                have heq' : b₁ \ J.biUnion id = b₂ \ J.biUnion id := heq
                rw [← union_sdiff_of_subset hb₁.2, ← union_sdiff_of_subset hb₂.2, heq']
              · obtain ⟨hAsub, hAc⟩ := mem_powersetCard.mp (mem_coe.mp hA)
                have hd : Disjoint (J.biUnion id) A := disjoint_sdiff.mono_right hAsub
                refine ⟨J.biUnion id ∪ A, mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr
                  ⟨subset_univ _, ?_⟩, by rw [empty_union]; exact subset_union_left, disjoint_empty_left _⟩),
                  union_sdiff_cancel_left hd⟩
                rw [card_union_of_disjoint hd, hAc]; omega
            simp only [empty_union, disjoint_empty_left, and_true] at hKeq ⊢
            rw [hKeq, ← hr]
            norm_num
          · -- J.card > m => |J.biUnion id| > k => both counts 0
            have hB0 : (B.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
              have := card_le_card (mem_filter.mp hb).2.1
              rw [empty_union, hB.1 b (mem_filter.mp hb).1, hJbi_c] at this; omega
            have hK0 : (Kset.filter fun b => ∅ ∪ J.biUnion id ⊆ b ∧ Disjoint ∅ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
              have := card_le_card (mem_filter.mp hb).2.1
              rw [empty_union, (mem_powersetCard.mp (mem_filter.mp hb).1).2, hJbi_c] at this; omega
            rw [hB0, hK0]; simp
      rw [hsplit, sum_sub_distrib, sum_const, card_powersetCard, hPc, nsmul_eq_mul, mul_one]
      congr 1
      rw [← sum_mul]
      congr 1
      have hU_sum : ∑ J ∈ P.powersetCard m, ((B.filter fun b => J.biUnion id ⊆ b).card : ℤ) = (U_i.card : ℤ) := by
        have hpt : ∀ J ∈ P.powersetCard m, ((B.filter fun b => J.biUnion id ⊆ b).card : ℤ) =
            if J.biUnion id ∈ B then 1 else 0 := by
          intro J hJ
          obtain ⟨hJP, hJc⟩ := mem_powersetCard.mp hJ
          have hJbi_c : (J.biUnion id).card = k := by
            rw [card_biUnion (hPdisj.subset hJP)]
            simp only [id]
            rw [sum_congr rfl (fun e he => hP2 e (hJP he)), sum_const, hJc, smul_eq_mul]; omega
          by_cases hmem : J.biUnion id ∈ B
          · simp only [hmem, ↓reduceIte]
            have heq : B.filter (fun b => J.biUnion id ⊆ b) = {J.biUnion id} := by
              ext b; simp only [mem_filter, mem_singleton]
              exact ⟨fun ⟨hbB, hsub⟩ => (eq_of_subset_of_card_le hsub (by rw [hB.1 b hbB, hJbi_c])).symm,
                     fun h => by rw [h]; exact ⟨hmem, subset_rfl⟩⟩
            rw [heq, card_singleton]; rfl
          · simp only [hmem, ↓reduceIte]
            have heq : B.filter (fun b => J.biUnion id ⊆ b) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro b hb
              have hbeq : b = J.biUnion id :=
                (eq_of_subset_of_card_le (mem_filter.mp hb).2 (by rw [hB.1 b (mem_filter.mp hb).1, hJbi_c])).symm
              exact hmem (hbeq ▸ (mem_filter.mp hb).1)
            rw [heq, card_empty]; rfl
        rw [sum_congr rfl hpt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact hU_sum
    -- Hence T_i ≥ 1! Pick a transversal b ∈ B: then τ.1(b) = bᶜ ∈ B (complement closure), so σ i = i!
    have hTi_pos : 0 < (B.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card := by
      have : (0 : ℤ) < ((B.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card : ℤ) * (k + 1 : ℤ) := by
        have hU0 : (0 : ℤ) ≤ (U_i.card : ℤ) * (k + 1 : ℤ) := by positivity
        linarith
      by_contra h0
      have hzero : (B.filter fun b => ∅ ⊆ b ∧ Disjoint ∅ b ∧ ∀ e ∈ P, ¬ (e ⊆ b)).card = 0 := by omega
      rw [hzero] at this; norm_num at this
    obtain ⟨b, hb⟩ := card_pos.mp hTi_pos
    obtain ⟨hbB, _, _, hno⟩ := mem_filter.mp hb
    -- b hits every pair e ∈ P in exactly 1 element, hence b.map τ.1 = bᶜ!
    have hmap_compl : b.map τ.1.toEmbedding = bᶜ := by
      have hex1 : ∀ e ∈ P, (b ∩ e).card = 1 := by
        have hle1 : ∀ e ∈ P, (b ∩ e).card ≤ 1 := by
          intro e he; by_contra hgt
          have heq : b ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by rw [hP2 e he]; omega)
          exact hno e he (heq ▸ inter_subset_left)
        have hsum : ∑ e ∈ P, (b ∩ e).card = k := by
          have hunion : b = P.biUnion (fun e => b ∩ e) := by
            ext x; simp only [mem_biUnion, mem_inter]
            constructor
            · intro hxb
              have hxP : x ∈ P.biUnion id := by
                rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]
                exact ⟨mem_univ x, fun h => by
                  have hpos : 0 < F.card := card_pos.mpr ⟨x, h⟩; omega⟩
              obtain ⟨e, heP, hxe⟩ := mem_biUnion.mp hxP
              exact ⟨e, heP, hxb, hxe⟩
            · rintro ⟨_, _, hxb, _⟩; exact hxb
          have hd : (P : Set (Finset (Fin (2 * k)))).PairwiseDisjoint (fun e => b ∩ e) :=
            fun e₁ he₁ e₂ he₂ hne => (hPdisj he₁ he₂ hne).mono inter_subset_right inter_subset_right
          have hcard : b.card = ∑ e ∈ P, (b ∩ e).card := by
            conv_lhs => rw [hunion]
            exact card_biUnion hd
          rw [← hcard, hB.1 b hbB]
        intro e he; by_contra hne1
        have h0 : (b ∩ e).card = 0 := by have := hle1 e he; omega
        have hlt : ∑ e' ∈ P, (b ∩ e').card < P.card := by
          calc ∑ e' ∈ P, (b ∩ e').card
              = (b ∩ e).card + ∑ e' ∈ P.erase e, (b ∩ e').card := (add_sum_erase P _ he).symm
            _ = ∑ e' ∈ P.erase e, (b ∩ e').card := by rw [h0, zero_add]
            _ ≤ ∑ _e' ∈ P.erase e, 1 := sum_le_sum fun e' he' => hle1 e' (mem_of_mem_erase he')
            _ = P.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem he]
            _ < P.card := by omega
        omega
      ext x
      simp only [mem_map, Equiv.toEmbedding_apply, mem_compl]
      have hxP : x ∈ P.biUnion id := by
        rw [cycleOrbits_biUnion_eq hτ1_ord (by decide), mem_sdiff]
        exact ⟨mem_univ x, fun h => by
          have hpos : 0 < F.card := card_pos.mpr ⟨x, h⟩; omega⟩
      obtain ⟨e, heP, hxe⟩ := mem_biUnion.mp hxP
      obtain ⟨hτxe, hτxne⟩ := hP_pair e heP x hxe
      have he_eq : e = {x, τ.1 x} := (eq_of_subset_of_card_le
        (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [card_pair hτxne.symm, hP2 e heP])).symm
      have h1 := hex1 e heP
      rw [he_eq] at h1
      have hiff : τ.1 x ∈ b ↔ x ∉ b := by
        by_cases hxb : x ∈ b <;> by_cases hτxb : τ.1 x ∈ b
        · have hcap2 : b ∩ {x, τ.1 x} = {x, τ.1 x} := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [hcap2, card_pair hτxne.symm] at h1; omega
        · simp [hxb, hτxb]
        · simp [hxb, hτxb]
        · have hcap0 : b ∩ {x, τ.1 x} = ∅ := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
            rintro ⟨hzb, rfl | rfl⟩
            · exact hxb hzb
            · exact hτxb hzb
          rw [hcap0, card_empty] at h1; omega
      constructor
      · rintro ⟨a, hab, rfl⟩; rw [hτ_inv] at hiff; exact hiff.mp hab
      · intro hxnb; exact ⟨τ.1 x, hiff.mpr hxnb, hτ_inv x⟩
    obtain ⟨hbc, hcb⟩ := mem_colorClass_iff.mp hbB
    have hcompl_B : bᶜ ∈ B := (steiner_complement_closed (by omega) hkeven hB b).mp hbB
    obtain ⟨hbcc, hcbc⟩ := mem_colorClass_iff.mp hcompl_B
    have hsp := colorPermHom_spec (by omega) hc τ ⟨b, hbc⟩
    have hsubeq : permActKSub τ.1 ⟨b, hbc⟩ = ⟨bᶜ, hbcc⟩ := Subtype.ext hmap_compl
    rw [hsubeq, hcbc, hcb] at hsp
    exact hsp.symm
  -- Final Step: Pick m - 1 pairs S (size k - 2), leaving m + 1 pairs Q (size k + 2 = 2*(m + 1)).
  -- Each of the k + 1 = 2*m + 1 colours induces a τ-invariant perfect matching of size m + 1 (ODD!) on Y = univ \ S,
  -- hence must contain at least one τ-fixed pair e ∈ Q! Pigeonhole: 2*m + 1 > m + 1, CONTRADICTION!
  obtain ⟨A, hAP, hAc⟩ := exists_subset_card_eq (s := P) (n := m - 1) (by omega)
  let S := A.biUnion id
  let Q := P \ A
  have hQc : Q.card = m + 1 := by rw [card_sdiff_of_subset hAP, hPc, hAc]; omega
  have hSc : S.card = k - 2 := by
    rw [card_biUnion (hPdisj.subset hAP)]
    simp only [id]
    rw [sum_congr rfl (fun e he => hP2 e (hAP he)), sum_const, hAc, smul_eq_mul]; omega
  have hSmap : S.map τ.1.toEmbedding = S := by
    ext y; simp only [S, mem_map, mem_biUnion, id, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨e, heA, hxe⟩, rfl⟩; exact ⟨e, heA, (hP_pair e (hAP heA) x hxe).1⟩
    · rintro ⟨e, heA, hye⟩; exact ⟨τ.1 y, ⟨e, heA, (hP_pair e (hAP heA) y hye).1⟩, hτ_inv y⟩
  have hQ_sub : ∀ e ∈ Q, Disjoint e S := by
    intro e heQ
    have heP : e ∈ P := (mem_sdiff.mp heQ).1
    have heA : e ∉ A := (mem_sdiff.mp heQ).2
    rw [disjoint_right]
    intro x hxS hxe
    obtain ⟨e', he'A, hxe'⟩ := mem_biUnion.mp hxS
    exact disjoint_left.mp (hPdisj heP (hAP he'A) (fun h => heA (h ▸ he'A))) hxe hxe'
  -- For each colour i, show ∃ e ∈ Q with c (S ∪ e) = i!
  have hex_pair : ∀ i : Fin (k + 1), ∃ e ∈ Q,
      ∃ hc_card : (S ∪ e).card = k, c ⟨S ∪ e, hc_card⟩ = i := by
    intro i
    let B := colorClass k c i
    have hB : IsSteiner (k - 1) k (2 * k) B := colorClass_isSteiner (by omega) hc i
    have hτB : τ.1 ∈ AutSteiner B := colorClass_mem_autSteiner_of_fix (by omega) hc τ i (hfix_all_col i)
    -- By steiner_fixed_blocks_modEq (q = 2!), #(τ-fixed blocks containing S) ≡ λ_{k - 2} = m + 1 ≡ 1 (mod 2)!
    have hmod := steiner_fixed_blocks_modEq Nat.prime_two hτB hτ1_ord hSmap
    have hrep := steiner_card_containing_double (by omega) hB S (by omega)
    rw [hSc] at hrep
    have hsub1 : 2 * k - (k - 2) = k + 2 := by omega
    have hsub2 : k - (k - 2) = 2 := by omega
    rw [hsub1, hsub2] at hrep
    have hcho : (k + 2).choose 2 = (m + 1) * (k + 1) := by
      rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
      have hmul : (k + 2) * (k + 1) = 2 * ((m + 1) * (k + 1)) := by rw [hkm]; ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hcho] at hrep
    have hcnt : (B.filter (S ⊆ ·)).card = m + 1 := Nat.eq_of_mul_eq_mul_right (by omega) hrep
    rw [hcnt] at hmod
    have hfix_pos : 0 < (B.filter fun b => S ⊆ b ∧ b.map τ.1.toEmbedding = b).card := by
      by_contra h0
      have hzero : (B.filter fun b => S ⊆ b ∧ b.map τ.1.toEmbedding = b).card = 0 := by omega
      rw [hzero] at hmod
      change (m + 1) % 2 = 0 % 2 at hmod
      obtain ⟨t', ht'⟩ := hm_even
      omega
    obtain ⟨b, hb⟩ := card_pos.mp hfix_pos
    obtain ⟨hbB, hSb, hbmap⟩ := mem_filter.mp hb
    obtain ⟨A', F', hA'P, hF'F, hbeq, hbcard⟩ := inv_subset_decomp Nat.prime_two hτ1_ord hbmap
    have hF'0 : F' = ∅ := Finset.subset_empty.mp (hF'F.trans (card_eq_zero.mp hf_eq0).subset)
    rw [hF'0, union_empty] at hbeq
    have hAA' : A ⊆ A' := by
      intro e heA
      have he_ne : e.Nonempty := card_pos.mp (by rw [hP2 e (hAP heA)]; decide)
      obtain ⟨x, hxe⟩ := he_ne
      have hxb : x ∈ b := hSb (mem_biUnion.mpr ⟨e, heA, hxe⟩)
      rw [hbeq, mem_biUnion] at hxb
      obtain ⟨e', he'A', hxe'⟩ := hxb
      have hee' : e = e' := by
        by_contra hne
        exact disjoint_left.mp (hPdisj (hAP heA) (hA'P he'A') hne) hxe hxe'
      exact hee' ▸ he'A'
    have hA'c : A'.card = m := by
      have : b.card = k := hB.1 b hbB
      have : F'.card = 0 := by rw [hF'0]; rfl
      omega
    have hsdiff_c : (A' \ A).card = 1 := by rw [card_sdiff_of_subset hAA', hA'c, hAc]; omega
    obtain ⟨e, he_eq⟩ := card_eq_one.mp hsdiff_c
    have he_in : e ∈ A' \ A := by rw [he_eq]; exact mem_singleton_self e
    have heQ : e ∈ Q := mem_sdiff.mpr ⟨hA'P (mem_sdiff.mp he_in).1, (mem_sdiff.mp he_in).2⟩
    have hbeq2 : b = S ∪ e := by
      have hA'eq : A' = A ∪ {e} := by
        rw [← union_sdiff_of_subset hAA', he_eq]
      rw [hbeq, hA'eq, Finset.union_biUnion, Finset.singleton_biUnion]
      rfl
    obtain ⟨hbc, hcb⟩ := mem_colorClass_iff.mp hbB
    have hcard_Se : (S ∪ e).card = k := hbeq2 ▸ hbc
    refine ⟨e, heQ, hcard_Se, ?_⟩
    have hsub : (⟨S ∪ e, hcard_Se⟩ : KSub (2 * k) k) = ⟨b, hbc⟩ := Subtype.ext hbeq2.symm
    rw [hsub, hcb]
  -- Define injection Fin (k + 1) → Q via hex_pair, contradicting k + 1 = 2*m + 1 > m + 1 = Q.card!
  let f : Fin (k + 1) → Finset (Fin (2 * k)) := fun i => (hex_pair i).choose
  have hf_mem : ∀ i, f i ∈ Q := fun i => (hex_pair i).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro i j hij
    obtain ⟨_, hci, h1⟩ := (hex_pair i).choose_spec
    obtain ⟨_, hcj, h2⟩ := (hex_pair j).choose_spec
    have hsub : (⟨S ∪ f i, hci⟩ : KSub (2 * k) k) = ⟨S ∪ f j, hcj⟩ :=
      Subtype.ext (by change S ∪ f i = S ∪ f j; rw [hij])
    rw [← h1, ← h2, hsub]
  have hle : (univ : Finset (Fin (k + 1))).card ≤ Q.card := by
    calc (univ : Finset (Fin (k + 1))).card
        = ((univ : Finset (Fin (k + 1))).image f).card := (card_image_of_injective _ hf_inj).symm
      _ ≤ Q.card := card_le_card (fun e he => by obtain ⟨i, _, rfl⟩ := mem_image.mp he; exact hf_mem i)
  rw [card_univ, Fintype.card_fin, hQc] at hle
  omega

/-- **Faithful Colour-Action Embedding Theorem (ALL `k = 2^m ≥ 4`, including `k = 16`)**:
For every power of two `k = 2^m ≥ 4` and every admissible `(k + 1)`-colouring `c`:
1. The colour-fixing subgroup is TRIVIAL (`ColorFixingSubgroup k c = ⊥`).
2. `colorPermHom` is INJECTIVE, embedding `AutColoring k c` faithfully into `Equiv.Perm (Fin (k + 1))`! -/
theorem colorPermHom_injective_of_pow_two {m : ℕ} (hm : 2 ≤ m)
    {c : KSub (2 * 2 ^ m) (2 ^ m) → Fin (2 ^ m + 1)} (hc : IsAdmissible (2 ^ m) c) :
    Function.Injective (colorPermHom (by positivity) hc) := by
  have hk4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h4 : 4 ∣ 2 ^ m := by
    have : m = 2 + (m - 2) := by omega
    rw [this, pow_add]; exact dvd_mul_right 4 _
  have hodd := autColoring_odd_order_of_four_dvd hk4 h4 hc
  rw [injective_iff_map_eq_one]
  intro g hg1
  by_contra hne
  have hord_gt1 : 1 < orderOf g := by
    have hpos : 0 < orderOf g := orderOf_pos g
    have hne1 : orderOf g ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
    omega
  set q := (orderOf g).minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd_ord : q ∣ orderOf g := Nat.minFac_dvd _
  obtain ⟨r, hr⟩ := hq_dvd_ord
  let h := g ^ r
  have hh_ord : orderOf h = q := by
    rw [orderOf_pow, hr]
    have hpos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr
      omega
    rw [Nat.gcd_eq_right (dvd_mul_left r q), Nat.mul_div_cancel _ hpos]
  have hh_ker : colorPermHom (by positivity) hc h = 1 := by
    simp only [h, map_pow, hg1, one_pow]
  have hh_fix : h.1 ∈ ColorFixingSubgroup (2 ^ m) c :=
    (mem_ker_colorPermHom_iff (by positivity) hc h).mp hh_ker
  have hh1_ord : orderOf h.1 = q := by rwa [Subgroup.orderOf_coe]
  have ⟨hq_dvd_pow, _⟩ := colorFixing_prime_order_dvd_and_fpf (by positivity) hc hh_fix hq hh1_ord
  have hq_eq2 : q = 2 := by
    have h2 : q ∣ 2 := hq.dvd_of_dvd_pow hq_dvd_pow
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
  have h2_dvd_card : 2 ∣ Fintype.card (AutColoring (2 ^ m) c) := by
    have hq_dvd : q ∣ Fintype.card (AutColoring (2 ^ m) c) := by
      rw [← hh_ord]; exact orderOf_dvd_card
    rwa [hq_eq2] at hq_dvd
  obtain ⟨u, hu⟩ := hodd
  obtain ⟨w, hw⟩ := h2_dvd_card
  omega

end ConjugacyAndInvolutionExclusion

end Erdos835
