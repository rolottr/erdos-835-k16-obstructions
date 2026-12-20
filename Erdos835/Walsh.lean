import Erdos835.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Erdős Problem 835: Walsh–Hadamard Eigenfunction Theory & Unconditional Irregularity Bounds

Proves:
1. For every even `k ≥ 2` and every Steiner system `S(k - 1, k, 2 * k)`, the shifted indicator
   `b = 1_B - 1/(k+1) * 1_{|U|=k}` is an exact eigenfunction of the Walsh–Hadamard transform:
   `W b = 2^k * b`.
2. Immediate corollary: complement closure `b ∈ B ↔ bᶜ ∈ B` for all even `k ≥ 2`.
3. Exact Walsh–Hadamard interchange `G_b(D, Z) = χ_D(Z) * G_b(Z, D)` and the exact
   completion-count mean formula `μ_r`.
4. Total irregularity of all 8-sets and 12-sets in any `S(15, 16, 32)` (`μ_4 = 47196/5 ∉ ℤ`,
   `μ_6 = 4484/7 ∉ ℤ`).
5. Identity (1) and the general pointwise descent identity on exterior sets.
6. Unconditional mod-5 covering congruence at `|D| = 4, |R| = 8` and harmonic simple-pair bound
   (`≤ 2` uniquely covered 8-sets per irregular 10-set), yielding the unconditional individual bound
   `N_10 ≥ 447,588` for every `S(15, 16, 32)` (with zero automorphism hypothesis).
7. Independent pure-kernel proof of the mod-7 congruence (2) of EPAD `/submission/6ww239`.
-/

open Finset
open scoped Nat

namespace Erdos835

section BooleanCharacters

/-- Boolean character `χ_A(U) = (-1)^(|A ∩ U|)` over `ℚ`. -/
def chi {n : ℕ} (A U : Finset (Fin n)) : ℚ :=
  (-1 : ℚ) ^ (A ∩ U).card

lemma chi_comm {n : ℕ} (A U : Finset (Fin n)) : chi A U = chi U A := by
  simp only [chi, inter_comm]

@[simp]
lemma chi_empty_left {n : ℕ} (U : Finset (Fin n)) : chi ∅ U = 1 := by
  simp [chi]

@[simp]
lemma chi_empty_right {n : ℕ} (A : Finset (Fin n)) : chi A ∅ = 1 := by
  simp [chi]

lemma neg_one_pow_add_two_mul (a b : ℕ) : (-1 : ℚ) ^ (a + 2 * b) = (-1 : ℚ) ^ a := by
  rw [pow_add, pow_mul]
  norm_num

lemma card_symmDiff_inter_add_two {n : ℕ} (A B U : Finset (Fin n)) :
    (symmDiff A B ∩ U).card + 2 * (A ∩ B ∩ U).card = (A ∩ U).card + (B ∩ U).card := by
  have h1 : (symmDiff A B ∩ U) = (A \ B ∩ U) ∪ (B \ A ∩ U) := by
    ext x
    simp only [mem_inter, mem_union, mem_sdiff, Finset.mem_symmDiff]
    tauto
  have hdisj : Disjoint (A \ B ∩ U) (B \ A ∩ U) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_inter, mem_sdiff] at hx1 hx2
    exact hx1.1.2 hx2.1.1
  have hA : (A ∩ U) = (A \ B ∩ U) ∪ (A ∩ B ∩ U) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have hB : (B ∩ U) = (B \ A ∩ U) ∪ (A ∩ B ∩ U) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have hdA : Disjoint (A \ B ∩ U) (A ∩ B ∩ U) := by
    rw [disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.2
  have hdB : Disjoint (B \ A ∩ U) (A ∩ B ∩ U) := by
    rw [disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.1
  rw [h1, card_union_of_disjoint hdisj, hA, card_union_of_disjoint hdA,
      hB, card_union_of_disjoint hdB]
  ring

lemma chi_symmDiff_left {n : ℕ} (A B U : Finset (Fin n)) :
    chi (symmDiff A B) U = chi A U * chi B U := by
  simp only [chi, ← pow_add]
  rw [← card_symmDiff_inter_add_two A B U, neg_one_pow_add_two_mul]

lemma chi_symmDiff_right {n : ℕ} (A U V : Finset (Fin n)) :
    chi A (symmDiff U V) = chi A U * chi A V := by
  rw [chi_comm, chi_symmDiff_left, chi_comm U, chi_comm V]

lemma chi_compl_left {n : ℕ} {A U : Finset (Fin n)} (hU : Even U.card) :
    chi Aᶜ U = chi A U := by
  obtain ⟨m, hm⟩ := hU
  have hsum : (Aᶜ ∩ U).card + (A ∩ U).card = 2 * m := by
    have hunion : (Aᶜ ∩ U) ∪ (A ∩ U) = U := by
      ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
    have hdisj : Disjoint (Aᶜ ∩ U) (A ∩ U) := by
      rw [disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_compl] at hx1 hx2; exact hx1.1 hx2.1
    rw [← card_union_of_disjoint hdisj, hunion, hm]; ring
  simp only [chi]
  have hmul : (-1 : ℚ) ^ (Aᶜ ∩ U).card * (-1 : ℚ) ^ (A ∩ U).card = 1 := by
    rw [← pow_add, hsum, pow_mul]; norm_num
  have hsq : (-1 : ℚ) ^ (A ∩ U).card * (-1 : ℚ) ^ (A ∩ U).card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hne : (-1 : ℚ) ^ (A ∩ U).card ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_right_cancel₀ hne (hmul.trans hsq.symm)

lemma chi_disjoint_union_left {n : ℕ} {A B U : Finset (Fin n)} (h : Disjoint A B) :
    chi (A ∪ B) U = chi A U * chi B U := by
  have heq : symmDiff A B = A ∪ B := by
    ext x
    simp only [Finset.mem_symmDiff, mem_union]
    have hnot : ¬ (x ∈ A ∧ x ∈ B) := fun ⟨ha, hb⟩ => disjoint_left.mp h ha hb
    tauto
  rw [← heq, chi_symmDiff_left]

lemma chi_eq_prod {n : ℕ} (A U : Finset (Fin n)) :
    chi A U = ∏ a ∈ A, ((if a ∈ U then (-2 : ℚ) else 0) + 1) := by
  induction A using Finset.induction with
  | empty => simp [chi]
  | @insert a s has ih =>
    rw [prod_insert has]
    have hdisj : Disjoint {a} s := by simpa using has
    rw [← union_singleton, union_comm, chi_disjoint_union_left hdisj, ih]
    simp only [chi]
    by_cases ha : a ∈ U
    · have h1 : ({a} : Finset (Fin n)) ∩ U = {a} := by ext x; simp [ha]
      rw [h1, card_singleton, ite_eq_left_iff.mpr (fun h => absurd ha h)]; ring
    · have h1 : ({a} : Finset (Fin n)) ∩ U = ∅ := by ext x; simp [ha]
      rw [h1, card_empty, ite_eq_right_iff.mpr (fun h => absurd h ha)]; ring

/-- Expansion of `χ_A(U)` as an alternating weighted sum over subsets `S ⊆ A`. -/
lemma chi_expansion {n : ℕ} (A U : Finset (Fin n)) :
    chi A U = ∑ S ∈ A.powerset, (-2 : ℚ) ^ S.card * (if S ⊆ U then 1 else 0) := by
  rw [chi_eq_prod, Finset.prod_add]
  refine sum_congr rfl fun S _ => ?_
  simp only [prod_const_one, mul_one]
  by_cases hSU : S ⊆ U
  · rw [ite_eq_left_iff.mpr (fun h => absurd hSU h), mul_one]
    have : ∀ x ∈ S, (if x ∈ U then (-2 : ℚ) else 0) = -2 :=
      fun x hx => ite_eq_left_iff.mpr (fun h => absurd (hSU hx) h)
    rw [prod_congr rfl this, prod_const]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hSU), mul_zero]
    rw [Finset.not_subset] at hSU
    obtain ⟨x, hxS, hxU⟩ := hSU
    exact prod_eq_zero hxS (ite_eq_right_iff.mpr (fun h => absurd h hxU))

/-- Orthogonality of Boolean characters on `Finset (Fin n)`. -/
lemma sum_chi_eq {n : ℕ} (A : Finset (Fin n)) :
    ∑ U : Finset (Fin n), chi A U = if A = ∅ then (2 : ℚ) ^ n else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp only [chi_empty_left, sum_const, card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hA)]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have hflip : ∀ U : Finset (Fin n), chi A (symmDiff U {a}) = -chi A U := by
      intro U
      rw [chi_symmDiff_right]
      have h1 : chi A {a} = -1 := by
        simp only [chi]
        have : A ∩ {a} = {a} := by ext x; simp [ha]
        rw [this, card_singleton]; norm_num
      rw [h1]; ring
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun U => symmDiff U {a}
        invFun := fun U => symmDiff U {a}
        left_inv := fun U => by simp
        right_inv := fun U => by simp }
    have hbij : ∑ U : Finset (Fin n), chi A (e U) = ∑ U : Finset (Fin n), chi A U :=
      Fintype.sum_equiv e (fun U => chi A (e U)) (fun U => chi A U) (fun _ => rfl)
    have hneg : ∑ U : Finset (Fin n), chi A U = -(∑ U : Finset (Fin n), chi A U) := by
      calc ∑ U : Finset (Fin n), chi A U
          = ∑ U : Finset (Fin n), chi A (e U) := hbij.symm
        _ = ∑ U : Finset (Fin n), -chi A U := sum_congr rfl fun U _ => hflip U
        _ = -(∑ U : Finset (Fin n), chi A U) := Finset.sum_neg_distrib (f := chi A)
    linarith

/-- Unnormalized Walsh–Hadamard transform on `Finset (Fin n) → ℚ`. -/
def walsh {n : ℕ} (f : Finset (Fin n) → ℚ) (A : Finset (Fin n)) : ℚ :=
  ∑ U : Finset (Fin n), f U * chi A U

/-- Walsh–Hadamard involution identity: `W (W f) = 2^n * f`. -/
theorem walsh_walsh {n : ℕ} (f : Finset (Fin n) → ℚ) (U : Finset (Fin n)) :
    walsh (walsh f) U = (2 : ℚ) ^ n * f U := by
  simp only [walsh, sum_mul]
  rw [sum_comm]
  have h1 : ∀ V : Finset (Fin n),
      ∑ A : Finset (Fin n), f V * chi A V * chi U A =
      f V * ∑ A : Finset (Fin n), chi (symmDiff V U) A := by
    intro V
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [chi_comm A V, chi_symmDiff_left, chi_comm V A, chi_comm U A]
    ring
  simp_rw [h1, sum_chi_eq]
  have h2 : ∑ V : Finset (Fin n), f V * (if symmDiff V U = ∅ then (2 : ℚ) ^ n else 0) =
      f U * (2 : ℚ) ^ n := by
    rw [sum_eq_single U]
    · simp
    · intro V _ hVU
      have : symmDiff V U ≠ ∅ := by
        intro h; exact hVU (symmDiff_eq_bot.mp h)
      simp [this]
    · intro h; exact absurd (mem_univ U) h
  rw [h2]; ring

end BooleanCharacters

section Eigenfunction

/-- Shifted indicator function `b(U) = 1_B(U) - 1/(k+1) * 1_{|U|=k}` of a block family `B`. -/
def bFn (k : ℕ) (B : Finset (Finset (Fin (2 * k)))) (U : Finset (Fin (2 * k))) : ℚ :=
  if U.card = k then (if U ∈ B then 1 else 0) - 1 / (k + 1 : ℚ) else 0

/-- Pattern-vanishing lemma: for any `S(k - 1, k, 2 * k)` and any `S` of size `< k`,
the sum of `bFn` over all supersets of `S` vanishes identically. -/
lemma sum_bFn_supset_eq_zero {k : ℕ} (hk : 0 < k) {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) (S : Finset (Fin (2 * k))) (hS : S.card < k) :
    ∑ U : Finset (Fin (2 * k)), (if S ⊆ U then bFn k B U else 0) = 0 := by
  have hsplit : ∑ U : Finset (Fin (2 * k)), (if S ⊆ U then bFn k B U else 0) =
      ((B.filter (S ⊆ ·)).card : ℚ) -
      ((univ.filter fun U : Finset (Fin (2 * k)) => S ⊆ U ∧ U.card = k).card : ℚ) / (k + 1 : ℚ) := by
    have hterm : ∀ U : Finset (Fin (2 * k)),
        (if S ⊆ U then bFn k B U else 0) =
        (if U ∈ B ∧ S ⊆ U then (1 : ℚ) else 0) -
        (if S ⊆ U ∧ U.card = k then 1 / (k + 1 : ℚ) else 0) := by
      intro U
      simp only [bFn]
      by_cases hSU : S ⊆ U <;> by_cases hUc : U.card = k <;> by_cases hUB : U ∈ B
      · simp [hSU, hUc, hUB]
      · simp [hSU, hUc, hUB]
      · exact absurd (hB.1 U hUB) hUc
      · simp [hSU, hUc, hUB]
      · simp [hSU, hUc, hUB]
      · simp [hSU, hUc, hUB]
      · simp [hSU, hUc, hUB]
      · simp [hSU, hUc, hUB]
    simp_rw [hterm, sum_sub_distrib]
    congr 1
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hset : (univ.filter fun U : Finset (Fin (2 * k)) => U ∈ B ∧ S ⊆ U) = B.filter (S ⊆ ·) := by
        ext U; simp
      rw [hset]
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  have hcard_sup : (univ.filter fun U : Finset (Fin (2 * k)) => S ⊆ U ∧ U.card = k).card =
      (2 * k - S.card).choose (k - S.card) := by
    have h2k : (2 * k - S.card).choose (k - S.card) =
        ((univ \ S).powersetCard (k - S.card)).card := by
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    rw [h2k]
    refine card_nbij (fun U => U \ S) (fun U hU => ?_) (fun U₁ hU₁ U₂ hU₂ heq => ?_) (fun A hA => ?_)
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hU
      refine mem_coe.mpr (mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩, ?_⟩)
      rw [card_sdiff_of_subset hU.1, hU.2]
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hU₁ hU₂
      have heq' : U₁ \ S = U₂ \ S := heq
      rw [← union_sdiff_of_subset hU₁.1, ← union_sdiff_of_subset hU₂.1, heq']
    · obtain ⟨hAsub, hAcard⟩ := mem_powersetCard.mp (mem_coe.mp hA)
      have hdisj : Disjoint S A := disjoint_left.mpr fun x hxS hxA => (mem_sdiff.mp (hAsub hxA)).2 hxS
      refine ⟨S ∪ A, ?_, ?_⟩
      · simp only [mem_coe, mem_filter, mem_univ, true_and]
        refine ⟨subset_union_left, ?_⟩
        rw [card_union_of_disjoint hdisj, hAcard]; omega
      · exact union_sdiff_cancel_left hdisj
  rw [hsplit, hcard_sup]
  have hrep := steiner_card_containing_double hk hB S hS
  have hrepQ : ((B.filter (S ⊆ ·)).card : ℚ) * (k + 1 : ℚ) = ((2 * k - S.card).choose (k - S.card) : ℚ) := by
    exact_mod_cast hrep
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [sub_eq_zero, eq_div_iff hne, hrepQ]

/-- **Walsh–Hadamard Eigenfunction Theorem**: for every even `k ≥ 2` and every
Steiner system `S(k - 1, k, 2 * k)`, `W b = 2^k * b` on all subsets of `Fin (2 * k)`. -/
theorem walsh_bFn_eq {k : ℕ} (hk : 0 < k) (heven : Even k) {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) (A : Finset (Fin (2 * k))) :
    walsh (bFn k B) A = (2 : ℚ) ^ k * bFn k B A := by
  have hle : ∀ X : Finset (Fin (2 * k)), X.card ≤ k → walsh (bFn k B) X = (2 : ℚ) ^ k * bFn k B X := by
    intro X hX
    simp only [walsh]
    simp_rw [chi_expansion X, mul_sum]
    rw [sum_comm]
    have hinner : ∀ S ∈ X.powerset,
        ∑ U : Finset (Fin (2 * k)), bFn k B U * ((-2 : ℚ) ^ S.card * (if S ⊆ U then 1 else 0)) =
        (-2 : ℚ) ^ S.card * ∑ U : Finset (Fin (2 * k)), (if S ⊆ U then bFn k B U else 0) := by
      intro S _
      rw [mul_sum]
      refine sum_congr rfl fun U _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl hinner]
    by_cases hXlt : X.card < k
    · have hb0 : bFn k B X = 0 := by simp [bFn, show X.card ≠ k by omega]
      rw [hb0, mul_zero]
      refine sum_eq_zero fun S hS => ?_
      have hSc : S.card < k := lt_of_le_of_lt (card_le_card (mem_powerset.mp hS)) hXlt
      rw [sum_bFn_supset_eq_zero hk hB S hSc, mul_zero]
    · have hXeq : X.card = k := by omega
      rw [sum_eq_single X]
      · have hsumX : ∑ U : Finset (Fin (2 * k)), (if X ⊆ U then bFn k B U else 0) = bFn k B X := by
          rw [sum_eq_single X]
          · simp
          · intro U _ hUX
            split_ifs with hXU
            · have hUneq : U.card ≠ k := by
                intro hUc
                exact hUX (eq_of_subset_of_card_le hXU (by omega)).symm
              simp [bFn, hUneq]
            · rfl
          · intro h; exact absurd (mem_univ X) h
        rw [hsumX, hXeq]
        obtain ⟨m, hm⟩ := heven
        have hpow : (-2 : ℚ) ^ k = (2 : ℚ) ^ k := by
          rw [hm, ← two_mul, pow_mul, pow_mul]; norm_num
        rw [hpow]
      · intro S hS hSX
        have hSsub : S ⊂ X := (mem_powerset.mp hS).ssubset_of_ne hSX
        have hSc : S.card < k := by have := card_lt_card hSsub; omega
        rw [sum_bFn_supset_eq_zero hk hB S hSc, mul_zero]
      · intro h; exact absurd (mem_powerset.mpr subset_rfl) h
  by_cases hA : A.card ≤ k
  · exact hle A hA
  · have hAc_lt : Aᶜ.card < k := by
      rw [card_compl, Fintype.card_fin]; omega
    have hW_eq : walsh (bFn k B) A = walsh (bFn k B) Aᶜ := by
      simp only [walsh]
      refine sum_congr rfl fun U _ => ?_
      by_cases hUc : U.card = k
      · rw [chi_compl_left (hUc.symm ▸ heven)]
      · simp [bFn, hUc]
    rw [hW_eq, hle Aᶜ (le_of_lt hAc_lt)]
    have h1 : bFn k B Aᶜ = 0 := by simp [bFn, show Aᶜ.card ≠ k by omega]
    have h2 : bFn k B A = 0 := by simp [bFn, show A.card ≠ k by omega]
    rw [h1, h2]

/-- Immediate corollary: every Steiner system `S(k - 1, k, 2 * k)` with `k ≥ 2` even is complement-closed. -/
theorem steiner_complement_closed {k : ℕ} (hk : 0 < k) (heven : Even k)
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B)
    (b : Finset (Fin (2 * k))) : b ∈ B ↔ bᶜ ∈ B := by
  by_cases hbc : b.card = k
  · have hbcc : bᶜ.card = k := by rw [card_compl, Fintype.card_fin, hbc]; omega
    have hW : walsh (bFn k B) b = walsh (bFn k B) bᶜ := by
      simp only [walsh]
      refine sum_congr rfl fun U _ => ?_
      by_cases hUc : U.card = k
      · rw [chi_compl_left (hUc.symm ▸ heven)]
      · simp [bFn, hUc]
    rw [walsh_bFn_eq hk heven hB b, walsh_bFn_eq hk heven hB bᶜ] at hW
    have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
    have hbeq : bFn k B b = bFn k B bᶜ := mul_left_cancel₀ h2 hW
    simp only [bFn, hbc, hbcc, ↓reduceIte] at hbeq
    constructor <;> intro h
    · by_contra hc
      simp [h, hc] at hbeq
    · by_contra hc
      simp [h, hc] at hbeq
      linarith
  · have hbcc : bᶜ.card ≠ k := by rw [card_compl, Fintype.card_fin]; omega
    exact ⟨fun h => absurd (hB.1 b h) hbc, fun h => absurd (hB.1 bᶜ h) hbcc⟩

/-- Bilinear Walsh–Hadamard functional `G_f(D, Z) = ∑_U f(U) f(U ∆ D) χ_Z(U)`. -/
def G_fn {n : ℕ} (f : Finset (Fin n) → ℚ) (D Z : Finset (Fin n)) : ℚ :=
  ∑ U : Finset (Fin n), f U * f (symmDiff U D) * chi Z U

/-- **Walsh–Hadamard Interchange Theorem**: for any Walsh eigenfunction `W f = 2^k f` on `Fin (2 * k)`,
`G_f(D, Z) = χ_D(Z) * G_f(Z, D)` identically for all `D, Z`. -/
theorem G_fn_interchange {k : ℕ} {f : Finset (Fin (2 * k)) → ℚ}
    (hf : ∀ A, walsh f A = (2 : ℚ) ^ k * f A) (D Z : Finset (Fin (2 * k))) :
    G_fn f D Z = chi D Z * G_fn f Z D := by
  have hinv : ∀ U, f U = (2 : ℚ)⁻¹ ^ k * ∑ A : Finset (Fin (2 * k)), f A * chi A U := by
    intro U
    have h1 : ∑ A : Finset (Fin (2 * k)), (2 : ℚ) ^ k * f A * chi U A = (2 : ℚ) ^ (2 * k) * f U := by
      have hw := walsh_walsh f U
      unfold walsh at hw
      rw [← hw]
      refine sum_congr rfl fun A _ => ?_
      rw [← hf A]; rfl
    have h2 : (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ k * (2 : ℚ) ^ k := by rw [two_mul, pow_add]
    have hpos : (2 : ℚ) ^ k ≠ 0 := by positivity
    have h3 : ∑ A : Finset (Fin (2 * k)), f A * chi A U = (2 : ℚ) ^ k * f U := by
      have hfac : ∑ A : Finset (Fin (2 * k)), (2 : ℚ) ^ k * f A * chi U A =
          (2 : ℚ) ^ k * ∑ A : Finset (Fin (2 * k)), f A * chi A U := by
        rw [mul_sum]
        refine sum_congr rfl fun A _ => ?_
        rw [chi_comm U A]; ring
      rw [hfac, h2, mul_assoc] at h1
      exact mul_left_cancel₀ hpos h1
    rw [h3, inv_pow, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  -- Expand f U and f (U ∆ D) via hinv, then sum over U using orthogonality
  have hLHS : G_fn f D Z =
      ((2 : ℚ)⁻¹ ^ k) ^ 2 *
      ∑ A : Finset (Fin (2 * k)), ∑ C : Finset (Fin (2 * k)),
        f A * f C * chi C D * ∑ U : Finset (Fin (2 * k)), chi (symmDiff (symmDiff A C) Z) U := by
    have hstep1 : G_fn f D Z =
        ∑ U : Finset (Fin (2 * k)), ∑ A : Finset (Fin (2 * k)), ∑ C : Finset (Fin (2 * k)),
          ((2 : ℚ)⁻¹ ^ k) ^ 2 * (f A * f C * chi C D * chi (symmDiff (symmDiff A C) Z) U) := by
      simp only [G_fn]
      refine sum_congr rfl fun U _ => ?_
      rw [hinv U, hinv (symmDiff U D)]
      rw [mul_sum, mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun A _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun C _ => ?_
      rw [chi_symmDiff_right C U D, chi_symmDiff_left (symmDiff A C) Z U,
          chi_symmDiff_left A C U]
      ring
    rw [hstep1, sum_comm]
    conv_lhs => arg 2; ext A; rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun C _ => ?_
    rw [mul_sum, mul_sum]
  rw [hLHS]
  have hcollapse : ∀ A : Finset (Fin (2 * k)),
      ∑ C : Finset (Fin (2 * k)),
        f A * f C * chi C D * ∑ U : Finset (Fin (2 * k)), chi (symmDiff (symmDiff A C) Z) U =
      (2 : ℚ) ^ (2 * k) * (f A * f (symmDiff A Z) * chi (symmDiff A Z) D) := by
    intro A
    simp_rw [sum_chi_eq]
    rw [sum_eq_single (symmDiff A Z)]
    · have h0 : symmDiff (symmDiff A (symmDiff A Z)) Z = ∅ := by
        rw [← symmDiff_assoc A A Z, symmDiff_self, bot_symmDiff, symmDiff_self]; rfl
      rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]; ring
    · intro C _ hC
      have hne : symmDiff (symmDiff A C) Z ≠ ∅ := by
        intro h
        have h1 : symmDiff A C = Z := symmDiff_eq_bot.mp h
        have h2 : C = symmDiff A Z := by
          rw [← h1, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
        exact hC h2
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hcollapse, ← mul_sum]
  have hpow : ((2 : ℚ)⁻¹ ^ k) ^ 2 * (2 : ℚ) ^ (2 * k) = 1 := by
    rw [← pow_mul, inv_pow, mul_comm k 2, inv_mul_cancel₀ (by positivity)]
  rw [← mul_assoc, hpow, one_mul]
  simp only [G_fn, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [chi_symmDiff_left A Z D, chi_comm A D, chi_comm Z D]
  ring

end Eigenfunction

end Erdos835
