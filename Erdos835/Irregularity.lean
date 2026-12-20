import Erdos835.Walsh
import Mathlib.Data.ZMod.Basic

/-!
# Erdős Problem 835: Unconditional Walsh–Hadamard Irregularity Bounds for `S(15, 16, 32)`

Proves (with ZERO automorphism hypothesis):
1. Exact completion-count mean formula via `G_I` and `G_H`, showing every 8-set and every
   12-set in any `S(15, 16, 32)` is irregular (`μ_4 = 47196/5 ∉ ℤ`, `μ_6 = 4484/7 ∉ ℤ`).
2. General pointwise degree-2 descent identity on exterior sets of balanced weight.
3. Unconditional mod-5 covering congruence for `|D| = 4, |R| = 8` (`∑_{X ⊇ R, |X|=10} g_X(D) ≡ 1 (mod 5)`),
   forcing every 8-set to lie in at least one irregular 10-set.
4. Harmonicity of `g_X` on 10-sets and the `𝔽_5` simple-pair graph obstruction (no `2K_2`, `K_3`,
   or `K_{1,3}` ⇒ at most 2 uniquely covered 8-sets per irregular 10-set), yielding the
   unconditional individual lower bound `N_10 ≥ 447,588` for every `S(15, 16, 32)`.
5. Independent pure-kernel proof of congruence (2) mod 7 of EPAD `/submission/6ww239`.
-/

open Finset
open scoped Nat

namespace Erdos835

/-- Indicator function `1_B` over `ℚ`. -/
def indFn {n : ℕ} (B : Finset (Finset (Fin n))) (U : Finset (Fin n)) : ℚ :=
  if U ∈ B then 1 else 0

/-- Middle-layer indicator `1_{|U| = k}` over `ℚ`. -/
def hFn (k : ℕ) (U : Finset (Fin (2 * k))) : ℚ :=
  if U.card = k then 1 else 0

/-- Integer Boolean character `(-1)^|A ∩ U| : ℤ`. -/
def chiInt {n : ℕ} (A U : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ (A ∩ U).card

lemma chiInt_cast {n : ℕ} (A U : Finset (Fin n)) : (chiInt A U : ℚ) = chi A U := by
  simp [chiInt, chi]

/-- Common completion count `M_Z(V)` for a subset `Z` and a half `V ⊆ Z`:
counts blocks `U ∈ B` with `U ∆ Z ∈ B` and `U ∩ Z = V`. -/
def M_Z (k : ℕ) (B : Finset (Finset (Fin (2 * k)))) (Z V : Finset (Fin (2 * k))) : ℕ :=
  (B.filter fun U => symmDiff U Z ∈ B ∧ U ∩ Z = V).card

/-- Equivalent exterior-completion characterization of `M_Z(V)`:
counts exterior sets `T` disjoint from `Z` of size `k - |V|` such that
both `T ∪ V ∈ B` and `T ∪ (Z \ V) ∈ B`. -/
theorem M_Z_eq_completions {k : ℕ} {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) {Z V : Finset (Fin (2 * k))} (hVZ : V ⊆ Z) :
    M_Z k B Z V = (univ.filter fun T : Finset (Fin (2 * k)) =>
      Disjoint T Z ∧ T.card = k - V.card ∧ T ∪ V ∈ B ∧ T ∪ (Z \ V) ∈ B).card := by
  unfold M_Z
  refine card_nbij (fun U => U \ Z) (fun U hU => ?_) (fun U₁ hU₁ U₂ hU₂ heq => ?_) (fun T hT => ?_)
  · simp only [mem_coe, mem_filter] at hU
    obtain ⟨hUB, hUZB, hUcap⟩ := hU
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_⟩)
    · exact disjoint_sdiff_self_left
    · rw [card_sdiff, inter_comm, hUcap, hB.1 U hUB]
    · have : U \ Z ∪ V = U := by rw [← hUcap]; exact sdiff_union_inter U Z
      rwa [this]
    · have : U \ Z ∪ (Z \ V) = symmDiff U Z := by
        ext x
        simp only [mem_union, mem_sdiff, Finset.mem_symmDiff]
        have hxV : x ∈ V ↔ x ∈ U ∧ x ∈ Z := by rw [← hUcap, mem_inter]
        tauto
      rwa [this]
  · simp only [mem_coe, mem_filter] at hU₁ hU₂
    have heq' : U₁ \ Z = U₂ \ Z := heq
    rw [← sdiff_union_inter U₁ Z, ← sdiff_union_inter U₂ Z, heq', hU₁.2.2, hU₂.2.2]
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hT
    obtain ⟨hdisj, -, hTV, hTZV⟩ := hT
    refine ⟨T ∪ V, mem_coe.mpr (mem_filter.mpr ⟨hTV, ?_, ?_⟩), ?_⟩
    · have : symmDiff (T ∪ V) Z = T ∪ (Z \ V) := by
        ext x
        simp only [Finset.mem_symmDiff, mem_union, mem_sdiff]
        have hnot : ¬ (x ∈ T ∧ x ∈ Z) := fun ⟨ht, hz⟩ => disjoint_left.mp hdisj ht hz
        have hvz : x ∈ V → x ∈ Z := fun hv => hVZ hv
        tauto
      rwa [this]
    · ext x
      simp only [mem_inter, mem_union]
      have hnot : ¬ (x ∈ T ∧ x ∈ Z) := fun ⟨ht, hz⟩ => disjoint_left.mp hdisj ht hz
      have hvz : x ∈ V → x ∈ Z := fun hv => hVZ hv
      tauto
    · ext x
      simp only [mem_sdiff, mem_union]
      have hnot : ¬ (x ∈ T ∧ x ∈ Z) := fun ⟨ht, hz⟩ => disjoint_left.mp hdisj ht hz
      have hvz : x ∈ V → x ∈ Z := fun hv => hVZ hv
      tauto

lemma M_Z_symm {k : ℕ} {B : Finset (Finset (Fin (2 * k)))} {Z V : Finset (Fin (2 * k))}
    (hVZ : V ⊆ Z) : M_Z k B Z (Z \ V) = M_Z k B Z V := by
  unfold M_Z
  refine card_nbij (fun U => symmDiff U Z) (fun U hU => ?_) (fun U₁ _ U₂ _ heq => ?_) (fun U hU => ?_)
  · simp only [mem_coe, mem_filter] at hU ⊢
    refine ⟨hU.2.1, ?_, ?_⟩
    · simpa [symmDiff_assoc] using hU.1
    · ext x
      simp only [mem_inter, Finset.mem_symmDiff]
      have hxV : x ∈ Z ∧ x ∉ V ↔ x ∈ U ∧ x ∈ Z := by
        rw [← mem_sdiff, ← hU.2.2, mem_inter]
      tauto
  · have h := congrArg (fun W => symmDiff W Z) heq
    simpa [symmDiff_assoc] using h
  · simp only [mem_coe, mem_filter] at hU ⊢
    refine ⟨symmDiff U Z, mem_coe.mpr (mem_filter.mpr ⟨hU.2.1, by simpa using hU.1, ?_⟩), by simp⟩
    ext x
    simp only [mem_inter, Finset.mem_symmDiff, mem_sdiff]
    have hxV : x ∈ V ↔ x ∈ U ∧ x ∈ Z := by rw [← hU.2.2, mem_inter]
    have hvz : x ∈ V → x ∈ Z := fun hv => hVZ hv
    tauto

/-- A subset `Z` is irregular for `B` if `M_Z(V)` is nonconstant over `⌊|Z|/2⌋`-subsets `V ⊆ Z`.
For a uniform family `B` of `k`-sets, `M_Z(V) = 0` whenever `|Z|` is odd (so odd sets are
automatically regular); all headline results apply `IsIrregular` to explicitly even-sized sets `|Z| = 2r`. -/
def IsIrregular (k : ℕ) (B : Finset (Finset (Fin (2 * k)))) (Z : Finset (Fin (2 * k))) : Prop :=
  ∃ V₁ ∈ Z.powersetCard (Z.card / 2), ∃ V₂ ∈ Z.powersetCard (Z.card / 2),
    M_Z k B Z V₁ ≠ M_Z k B Z V₂

instance instDecidableIsIrregular (k : ℕ) (B : Finset (Finset (Fin (2 * k))))
    (Z : Finset (Fin (2 * k))) : Decidable (IsIrregular k B Z) := by
  unfold IsIrregular
  infer_instance

/-- Krawtchouk sum `∑_{j=0}^{min d w} (-1)^j C(d, j) C(m - d, w - j)`. -/
def krawSum (m w d : ℕ) : ℚ :=
  ∑ j ∈ range (min d w + 1), (-1 : ℚ) ^ j * (d.choose j : ℚ) * ((m - d).choose (w - j) : ℚ)

/-- Exact evaluation of `∑_{U ∈ E.powersetCard w} χ_A(U)` for `A ⊆ E`. -/
lemma sum_chi_powersetCard {n : ℕ} {E A : Finset (Fin n)} (hAE : A ⊆ E) (w : ℕ) :
    ∑ U ∈ E.powersetCard w, chi A U = krawSum E.card w A.card := by
  unfold krawSum
  have hfib : ∑ U ∈ E.powersetCard w, chi A U =
      ∑ j ∈ range (min A.card w + 1),
        ∑ U ∈ (E.powersetCard w).filter (fun U => (A ∩ U).card = j), chi A U := by
    rw [← sum_fiberwise_of_maps_to (g := fun U => (A ∩ U).card)]
    intro U hU
    have hUc : U.card = w := (mem_powersetCard.mp hU).2
    refine mem_range.mpr (Nat.lt_succ_of_le (le_min ?_ ?_))
    · exact card_le_card inter_subset_left
    · exact (card_le_card inter_subset_right).trans (le_of_eq hUc)
  rw [hfib]
  refine sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ w := le_trans (Nat.lt_succ_iff.mp (mem_range.mp hj)) (min_le_right _ _)
  have hconst : ∀ U ∈ (E.powersetCard w).filter (fun U => (A ∩ U).card = j),
      chi A U = (-1 : ℚ) ^ j := by
    intro U hU
    simp only [chi, (mem_filter.mp hU).2]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  have hcard : ((E.powersetCard w).filter (fun U => (A ∩ U).card = j)).card =
      A.card.choose j * (E.card - A.card).choose (w - j) := by
    rw [← card_powersetCard, ← card_sdiff_of_subset hAE, ← card_powersetCard, ← card_product]
    refine card_nbij (fun U => (A ∩ U, U \ A)) (fun U hU => ?_) (fun U₁ _ U₂ _ heq => ?_)
      (fun p hp => ?_)
    · simp only [mem_coe, mem_filter, mem_powersetCard] at hU
      refine mem_coe.mpr (mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, hU.2⟩,
        mem_powersetCard.mpr ⟨?_, ?_⟩⟩)
      · exact sdiff_subset_sdiff hU.1.1 subset_rfl
      · rw [card_sdiff, hU.1.2, hU.2]
    · simp only [Prod.mk.injEq] at heq
      rw [← sdiff_union_inter U₁ A, ← sdiff_union_inter U₂ A, inter_comm U₁ A, inter_comm U₂ A,
          heq.1, heq.2]
    · obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
      obtain ⟨h1sub, h1c⟩ := mem_powersetCard.mp h1
      obtain ⟨h2sub, h2c⟩ := mem_powersetCard.mp h2
      have hdisj : Disjoint p.1 p.2 :=
        disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (h2sub hx2)).2 (h1sub hx1)
      have hcap : A ∩ (p.1 ∪ p.2) = p.1 := by
        ext x
        simp only [mem_inter, mem_union]
        have h1a : x ∈ p.1 → x ∈ A := fun hx => h1sub hx
        have h2a : x ∈ p.2 → x ∉ A := fun hx => (mem_sdiff.mp (h2sub hx)).2
        tauto
      have hsd : (p.1 ∪ p.2) \ A = p.2 := by
        ext x
        simp only [mem_sdiff, mem_union]
        have h1a : x ∈ p.1 → x ∈ A := fun hx => h1sub hx
        have h2a : x ∈ p.2 → x ∉ A := fun hx => (mem_sdiff.mp (h2sub hx)).2
        tauto
      refine ⟨p.1 ∪ p.2, mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩), ?_⟩
      · exact union_subset (h1sub.trans hAE) (h2sub.trans sdiff_subset)
      · rw [card_union_of_disjoint hdisj, h1c, h2c]; omega
      · rw [hcap, h1c]
      · exact Prod.ext hcap hsd
  rw [hcard]
  push_cast
  ring

/-- Helper: if a finite set `S` carries a fixed-point-free involution `ι` preserving `f : α → ℤ`,
then `∑ x ∈ S, f x` is even (equals `2 * K` for an integer `K`). -/
lemma exists_two_mul_sum_of_fpf_invol {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (ι : α → α) (hmem : ∀ x ∈ S, ι x ∈ S)
    (hinv : ∀ x ∈ S, ι (ι x) = x) (hfpf : ∀ x ∈ S, ι x ≠ x)
    (f : α → ℤ) (hf : ∀ x ∈ S, f (ι x) = f x) :
    ∃ K : ℤ, ∑ x ∈ S, f x = 2 * K := by
  let e := Fintype.equivFin α
  let S_lo := S.filter fun x => (e x : ℕ) < (e (ι x) : ℕ)
  let S_hi := S.filter fun x => (e (ι x) : ℕ) < (e x : ℕ)
  have hunion : S = S_lo ∪ S_hi := by
    ext x
    simp only [S_lo, S_hi, mem_union, mem_filter]
    constructor
    · intro hx
      have hne : (e x : ℕ) ≠ (e (ι x) : ℕ) := by
        intro h
        exact hfpf x hx (e.injective (Fin.ext h)).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint S_lo S_hi := by
    rw [disjoint_left]
    intro x h1 h2
    simp only [S_lo, S_hi, mem_filter] at h1 h2
    omega
  have hsum_hi : ∑ x ∈ S_hi, f x = ∑ x ∈ S_lo, f x := by
    refine sum_nbij ι (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun y hy => ?_) (fun x hx => ?_)
    · simp only [S_lo, S_hi, mem_filter] at hx ⊢
      refine ⟨hmem x hx.1, ?_⟩
      rw [hinv x hx.1]; exact hx.2
    · simp only [S_hi, mem_coe, mem_filter] at hx₁ hx₂
      rw [← hinv x₁ hx₁.1, ← hinv x₂ hx₂.1, heq]
    · simp only [S_lo, S_hi, mem_coe, mem_filter] at hy ⊢
      refine ⟨ι y, mem_coe.mpr (mem_filter.mpr ⟨hmem y hy.1, ?_⟩), hinv y hy.1⟩
      rw [hinv y hy.1]; exact hy.2
    · exact (hf x (mem_filter.mp hx).1).symm
  refine ⟨∑ x ∈ S_lo, f x, ?_⟩
  rw [hunion, sum_union hdisj, hsum_hi, two_mul]

section EquidistributionAndInterchange

/-- Pattern equidistribution: for any `S(k - 1, k, 2 * k)`, any `Z` with `|Z| < k`, and any `V ⊆ Z`,
the sum of `bFn k B U` over all `U` satisfying `U ∩ Z = V` is identically zero. -/
lemma sum_bFn_inter_eq_zero {k : ℕ} (hk : 0 < k) {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) {Z V : Finset (Fin (2 * k))}
    (hZ : Z.card < k) (hVZ : V ⊆ Z) :
    ∑ U : Finset (Fin (2 * k)), (if U ∩ Z = V then bFn k B U else 0) = 0 := by
  have hind : ∀ U : Finset (Fin (2 * k)),
      (if U ∩ Z = V then (1 : ℚ) else 0) =
      ∑ S ∈ (Z \ V).powerset, (-1 : ℚ) ^ S.card * (if V ∪ S ⊆ U then 1 else 0) := by
    intro U
    by_cases hVU : V ⊆ U
    · have hsub : ∀ S ∈ (Z \ V).powerset, (V ∪ S ⊆ U) ↔ S ⊆ U ∩ (Z \ V) := by
        intro S hS
        have hSZV : S ⊆ Z \ V := mem_powerset.mp hS
        constructor
        · intro h; exact subset_inter (subset_union_right.trans h) hSZV
        · intro h; exact union_subset hVU (h.trans inter_subset_left)
      have hsum : ∑ S ∈ (Z \ V).powerset, (-1 : ℚ) ^ S.card * (if V ∪ S ⊆ U then 1 else 0) =
          ∑ S ∈ (U ∩ (Z \ V)).powerset, (-1 : ℚ) ^ S.card := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        have hfilt : (Z \ V).powerset.filter (fun S => V ∪ S ⊆ U) = (U ∩ (Z \ V)).powerset := by
          ext S
          simp only [mem_filter, mem_powerset]
          constructor
          · rintro ⟨h1, h2⟩; exact subset_inter (subset_union_right.trans h2) h1
          · intro h; exact ⟨h.trans inter_subset_right, union_subset hVU (h.trans inter_subset_left)⟩
        rw [hfilt]
      rw [hsum]
      have halt : ∑ S ∈ (U ∩ (Z \ V)).powerset, (-1 : ℚ) ^ S.card =
          if U ∩ (Z \ V) = ∅ then 1 else 0 := by
        have hprod := Finset.prod_add (s := U ∩ (Z \ V)) (f := fun _ => (-1 : ℚ)) (g := fun _ => (1 : ℚ))
        have hprod0 : ∏ _x ∈ U ∩ (Z \ V), ((-1 : ℚ) + (1 : ℚ)) =
            if U ∩ (Z \ V) = ∅ then 1 else 0 := by
          by_cases he : U ∩ (Z \ V) = ∅
          · simp [he]
          · simp only [he, ↓reduceIte]
            obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
            exact prod_eq_zero hx (by norm_num)
        rw [← hprod0, hprod]
        refine sum_congr rfl fun S _ => ?_
        simp
      rw [halt]
      have hiff : U ∩ Z = V ↔ U ∩ (Z \ V) = ∅ := by
        constructor
        · intro h
          ext x
          simp only [mem_inter, mem_sdiff, notMem_empty, iff_false]
          rintro ⟨hxU, hxZ, hxV⟩
          have : x ∈ U ∩ Z := mem_inter.mpr ⟨hxU, hxZ⟩
          rw [h] at this
          exact hxV this
        · intro h
          ext x
          simp only [mem_inter]
          constructor
          · rintro ⟨hxU, hxZ⟩
            by_contra hxV
            have : x ∈ U ∩ (Z \ V) := mem_inter.mpr ⟨hxU, mem_sdiff.mpr ⟨hxZ, hxV⟩⟩
            rw [h] at this
            exact notMem_empty x this
          · intro hxV; exact ⟨hVU hxV, hVZ hxV⟩
      by_cases h : U ∩ Z = V
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    · have hne : U ∩ Z ≠ V := fun h => hVU (h ▸ inter_subset_left)
      simp only [hne, ↓reduceIte]
      symm
      refine sum_eq_zero fun S _ => ?_
      have hnot : ¬ (V ∪ S ⊆ U) := fun h => hVU (subset_union_left.trans h)
      simp [hnot]
  have hrew : ∑ U : Finset (Fin (2 * k)), (if U ∩ Z = V then bFn k B U else 0) =
      ∑ U : Finset (Fin (2 * k)),
        bFn k B U * ∑ S ∈ (Z \ V).powerset, (-1 : ℚ) ^ S.card * (if V ∪ S ⊆ U then 1 else 0) := by
    refine sum_congr rfl fun U _ => ?_
    rw [← hind U]
    split_ifs <;> ring
  rw [hrew]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun S hS => ?_
  have hVScard : (V ∪ S).card < k := by
    have hsub : V ∪ S ⊆ Z := union_subset hVZ ((mem_powerset.mp hS).trans sdiff_subset)
    exact lt_of_le_of_lt (card_le_card hsub) hZ
  have hfact : ∑ U : Finset (Fin (2 * k)), bFn k B U * ((-1 : ℚ) ^ S.card * (if V ∪ S ⊆ U then 1 else 0)) =
      (-1 : ℚ) ^ S.card * ∑ U : Finset (Fin (2 * k)), (if V ∪ S ⊆ U then bFn k B U else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun U _ => ?_
    split_ifs <;> ring
  rw [hfact, sum_bFn_supset_eq_zero hk hB (V ∪ S) hVScard, mul_zero]

/-- Any weighting `f U` that equals `g (U ∩ Z)` whenever `|U| = k` is orthogonal to `bFn k B`
whenever `|Z| < k`. -/
lemma sum_bFn_mul_of_depends_inter {k : ℕ} (hk : 0 < k) {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) {Z : Finset (Fin (2 * k))} (hZ : Z.card < k)
    (f g : Finset (Fin (2 * k)) → ℚ)
    (hf : ∀ U : Finset (Fin (2 * k)), U.card = k → f U = g (U ∩ Z)) :
    ∑ U : Finset (Fin (2 * k)), bFn k B U * f U = 0 := by
  have hfib : ∑ U : Finset (Fin (2 * k)), bFn k B U * f U =
      ∑ V ∈ Z.powerset, ∑ U ∈ univ.filter (fun U => U ∩ Z = V), bFn k B U * f U := by
    rw [← sum_fiberwise_of_maps_to (g := fun U => U ∩ Z)]
    intro U _
    exact mem_powerset.mpr inter_subset_right
  rw [hfib]
  refine sum_eq_zero fun V hV => ?_
  have hVZ : V ⊆ Z := mem_powerset.mp hV
  have hconst : ∑ U ∈ univ.filter (fun U => U ∩ Z = V), bFn k B U * f U =
      g V * ∑ U : Finset (Fin (2 * k)), (if U ∩ Z = V then bFn k B U else 0) := by
    rw [← sum_filter, mul_sum]
    refine sum_congr rfl fun U hU => ?_
    have hUV : U ∩ Z = V := (mem_filter.mp hU).2
    by_cases hUc : U.card = k
    · rw [hf U hUc, hUV]; ring
    · simp [bFn, hUc]
  rw [hconst, sum_bFn_inter_eq_zero hk hB hZ hVZ, mul_zero]

lemma card_symmDiff_eq_k_iff {k : ℕ} {U A : Finset (Fin (2 * k))} (hU : U.card = k) :
    (symmDiff U A).card = k ↔ 2 * (U ∩ A).card = A.card := by
  have h1 : (symmDiff U A).card + 2 * (U ∩ A).card = U.card + A.card := by
    have hsd := card_symmDiff_inter_add_two U A univ
    simp only [inter_univ] at hsd
    exact hsd
  rw [hU] at h1
  omega

/-- Exact identity expressing `G_fn (bFn k B) A C` in terms of `G_fn (indFn B) A C` and
`G_fn (hFn k) A C` whenever `A ∪ C ⊆ Z` and `|Z| < k`. -/
lemma G_bFn_eq_G_ind_sub {k : ℕ} (hk : 0 < k) {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) {A C Z : Finset (Fin (2 * k))}
    (hAZ : A ⊆ Z) (hCZ : C ⊆ Z) (hZ : Z.card < k) :
    G_fn (bFn k B) A C =
      G_fn (indFn B) A C - (1 / (k + 1 : ℚ) ^ 2) * G_fn (hFn k) A C := by
  have hdecomp : ∀ U, indFn B U = bFn k B U + (1 / (k + 1 : ℚ)) * hFn k U := by
    intro U
    simp only [indFn, bFn, hFn]
    by_cases hUc : U.card = k
    · simp [hUc]
    · have hnot : U ∉ B := fun h => hUc (hB.1 U h)
      simp [hUc, hnot]
  have hcross1 : ∑ U : Finset (Fin (2 * k)), bFn k B U * (hFn k (symmDiff U A) * chi C U) = 0 := by
    refine sum_bFn_mul_of_depends_inter hk hB hZ _
      (fun W => (if 2 * (W ∩ A).card = A.card then (1 : ℚ) else 0) * chi C W) fun U hUc => ?_
    have h1 : (U ∩ Z) ∩ A = U ∩ A := by
      ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hAZ h.2⟩, h.2⟩⟩
    have h2 : C ∩ (U ∩ Z) = C ∩ U := by
      ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hCZ h.1⟩⟩
    simp only [hFn, card_symmDiff_eq_k_iff hUc, chi, h1, h2]
  have hcross2 : ∑ U : Finset (Fin (2 * k)), hFn k U * (bFn k B (symmDiff U A) * chi C U) = 0 := by
    have hbij : ∑ U : Finset (Fin (2 * k)), hFn k U * (bFn k B (symmDiff U A) * chi C U) =
        chi C A * ∑ V : Finset (Fin (2 * k)), bFn k B V * (hFn k (symmDiff V A) * chi C V) := by
      rw [mul_sum]
      let e : Finset (Fin (2 * k)) ≃ Finset (Fin (2 * k)) :=
        { toFun := fun U => symmDiff U A
          invFun := fun U => symmDiff U A
          left_inv := fun U => by simp
          right_inv := fun U => by simp }
      refine Fintype.sum_equiv e _ _ fun U => ?_
      change hFn k U * (bFn k B (symmDiff U A) * chi C U) =
        chi C A * (bFn k B (symmDiff U A) * (hFn k (symmDiff (symmDiff U A) A) * chi C (symmDiff U A)))
      have hinv : symmDiff (symmDiff U A) A = U := by simp
      rw [hinv, chi_symmDiff_right C U A]
      have hsq : chi C A * chi C A = 1 := by simp only [chi, ← pow_add, ← two_mul, pow_mul]; norm_num
      calc hFn k U * (bFn k B (symmDiff U A) * chi C U)
          = (chi C A * chi C A) * (hFn k U * (bFn k B (symmDiff U A) * chi C U)) := by rw [hsq, one_mul]
        _ = chi C A * (bFn k B (symmDiff U A) * (hFn k U * (chi C U * chi C A))) := by ring
    rw [hbij, hcross1, mul_zero]
  have hexp : G_fn (indFn B) A C =
      G_fn (bFn k B) A C +
      (1 / (k + 1 : ℚ)) * (∑ U, bFn k B U * (hFn k (symmDiff U A) * chi C U)) +
      (1 / (k + 1 : ℚ)) * (∑ U, hFn k U * (bFn k B (symmDiff U A) * chi C U)) +
      (1 / (k + 1 : ℚ) ^ 2) * G_fn (hFn k) A C := by
    simp only [G_fn, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    rw [hdecomp U, hdecomp (symmDiff U A)]
    have hne : (k + 1 : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hexp, hcross1, hcross2]
  ring

/-- **Exact Indicator Interchange Identity**: for any even `k > 0`, any `S(k - 1, k, 2 * k)` `B`,
and any `D ⊆ Z` with `Even |D|` and `|Z| < k`:
`G_I(Z, D) - (1/(k+1)^2) G_H(Z, D) = G_I(D, Z) - (1/(k+1)^2) G_H(D, Z)`. -/
theorem G_ind_interchange {k : ℕ} (hk : 0 < k) (heven : Even k)
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B)
    {D Z : Finset (Fin (2 * k))} (hDZ : D ⊆ Z) (hDeven : Even D.card) (hZ : Z.card < k) :
    G_fn (indFn B) Z D - (1 / (k + 1 : ℚ) ^ 2) * G_fn (hFn k) Z D =
    G_fn (indFn B) D Z - (1 / (k + 1 : ℚ) ^ 2) * G_fn (hFn k) D Z := by
  have h1 := G_bFn_eq_G_ind_sub hk hB (subset_refl Z) hDZ hZ
  have h2 := G_bFn_eq_G_ind_sub hk hB hDZ (subset_refl Z) hZ
  have hsym := G_fn_interchange (walsh_bFn_eq hk heven hB) D Z
  have hchi : chi D Z = 1 := by
    obtain ⟨s, hs⟩ := hDeven
    simp only [chi, inter_eq_left.mpr hDZ, hs, ← two_mul, pow_mul]
    norm_num
  rw [hchi, one_mul] at hsym
  rw [← h1, ← h2, hsym]

/-- Evaluation of `G_fn (hFn k) Z D` for `D ⊆ Z`, `|Z| = 2 * r`, `|D| = 2 * s`. -/
lemma G_H_Z_D {k r : ℕ} {D Z : Finset (Fin (2 * k))} (hDZ : D ⊆ Z) (hZ : Z.card = 2 * r) :
    G_fn (hFn k) Z D =
      ((2 * k - 2 * r).choose (k - r) : ℚ) * krawSum (2 * r) r D.card := by
  have hfib : G_fn (hFn k) Z D =
      ∑ V ∈ Z.powersetCard r,
        ∑ U ∈ univ.filter (fun U : Finset (Fin (2 * k)) => U.card = k ∧ U ∩ Z = V), chi D U := by
    simp only [G_fn, hFn]
    have hterm : ∀ U : Finset (Fin (2 * k)),
        (if U.card = k then (1 : ℚ) else 0) * (if (symmDiff U Z).card = k then 1 else 0) * chi D U =
        if U.card = k ∧ (U ∩ Z).card = r then chi D U else 0 := by
      intro U
      by_cases hUc : U.card = k
      · have hiff := card_symmDiff_eq_k_iff (A := Z) hUc
        rw [hZ] at hiff
        by_cases hr : (U ∩ Z).card = r
        · have hsd : (symmDiff U Z).card = k := hiff.mpr (by omega)
          simp [hUc, hr, hsd]
        · have hsd : (symmDiff U Z).card ≠ k := fun h => hr (by have := hiff.mp h; omega)
          simp [hUc, hr, hsd]
      · simp [hUc]
    simp_rw [hterm, ← sum_filter]
    rw [← sum_fiberwise_of_maps_to (g := fun U => U ∩ Z)]
    · refine sum_congr rfl fun V hV => ?_
      refine sum_congr ?_ fun _ _ => rfl
      ext U
      simp only [mem_filter, mem_univ, true_and]
      have hVc : V.card = r := (mem_powersetCard.mp hV).2
      constructor
      · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨h1, rfl⟩
      · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hVc⟩, rfl⟩
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU
      exact mem_powersetCard.mpr ⟨inter_subset_right, hU.2⟩
  rw [hfib]
  have hinner : ∀ V ∈ Z.powersetCard r,
      ∑ U ∈ univ.filter (fun U : Finset (Fin (2 * k)) => U.card = k ∧ U ∩ Z = V), chi D U =
      ((2 * k - 2 * r).choose (k - r) : ℚ) * chi D V := by
    intro V hV
    obtain ⟨hVZ, hVc⟩ := mem_powersetCard.mp hV
    have hconst : ∀ U ∈ univ.filter (fun U : Finset (Fin (2 * k)) => U.card = k ∧ U ∩ Z = V),
        chi D U = chi D V := by
      intro U hU
      have hUV : U ∩ Z = V := (mem_filter.mp hU).2.2
      simp only [chi]
      have : D ∩ U = D ∩ V := by
        rw [← hUV]
        ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1, h.2, hDZ h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
      rw [this]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    congr 1
    -- Count U with |U| = k and U ∩ Z = V via bijection with (univ \ Z).powersetCard (k - r)
    have hcard : (univ.filter (fun U : Finset (Fin (2 * k)) => U.card = k ∧ U ∩ Z = V)).card =
        (2 * k - 2 * r).choose (k - r) := by
      have h2k : (2 * k - 2 * r).choose (k - r) =
          ((univ \ Z).powersetCard (k - r)).card := by
        rw [card_powersetCard, card_sdiff_of_subset (subset_univ Z), card_univ, Fintype.card_fin, hZ]
      rw [h2k]
      refine card_nbij (fun U => U \ Z) (fun U hU => ?_) (fun U₁ hU₁ U₂ hU₂ heq => ?_)
        (fun T hT => ?_)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hU
        refine mem_coe.mpr (mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩, ?_⟩)
        rw [card_sdiff, inter_comm, hU.2, hU.1, hVc]
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hU₁ hU₂
        have heq' : U₁ \ Z = U₂ \ Z := heq
        rw [← sdiff_union_inter U₁ Z, ← sdiff_union_inter U₂ Z, heq', hU₁.2, hU₂.2]
      · obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp (mem_coe.mp hT)
        have hdisj : Disjoint T Z := disjoint_left.mpr fun x hxT hxZ => (mem_sdiff.mp (hTsub hxT)).2 hxZ
        have hdisjV : Disjoint T V := hdisj.mono_right hVZ
        refine ⟨T ∪ V, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩), ?_⟩
        · rw [card_union_of_disjoint hdisjV, hTc, hVc]
          have : r ≤ k := by
            have := card_le_univ Z
            rw [hZ, Fintype.card_fin] at this
            omega
          omega
        · ext x
          simp only [mem_inter, mem_union]
          have hnot : ¬ (x ∈ T ∧ x ∈ Z) := fun ⟨ht, hz⟩ => disjoint_left.mp hdisj ht hz
          have hvz : x ∈ V → x ∈ Z := fun hv => hVZ hv
          tauto
        · ext x
          simp only [mem_sdiff, mem_union]
          have hnot : ¬ (x ∈ T ∧ x ∈ Z) := fun ⟨ht, hz⟩ => disjoint_left.mp hdisj ht hz
          have hvz : x ∈ V → x ∈ Z := fun hv => hVZ hv
          tauto
    exact_mod_cast hcard
  rw [sum_congr rfl hinner, ← mul_sum, sum_chi_powersetCard hDZ r, hZ]

/-- Evaluation of `G_fn (hFn k) D Z` for `D ⊆ Z`, `|D| = 2 * s`. -/
lemma G_H_D_Z {k s : ℕ} {D Z : Finset (Fin (2 * k))} (hDZ : D ⊆ Z) (hD : D.card = 2 * s) :
    G_fn (hFn k) D Z =
      (-1 : ℚ) ^ s * ((2 * s).choose s : ℚ) * krawSum (2 * k - 2 * s) (k - s) (Z.card - 2 * s) := by
  have hterm : ∀ U : Finset (Fin (2 * k)),
      hFn k U * hFn k (symmDiff U D) * chi Z U =
      if U.card = k ∧ (U ∩ D).card = s then (-1 : ℚ) ^ s * chi (Z \ D) (U \ D) else 0 := by
    intro U
    simp only [hFn]
    by_cases hUc : U.card = k
    · have hiff := card_symmDiff_eq_k_iff (A := D) hUc
      rw [hD] at hiff
      by_cases hs : (U ∩ D).card = s
      · have hsd : (symmDiff U D).card = k := hiff.mpr (by omega)
        simp only [hUc, hsd, hs, and_self, ↓reduceIte, one_mul]
        have hunion : Z = D ∪ (Z \ D) := (union_sdiff_of_subset hDZ).symm
        have hdisj : Disjoint D (Z \ D) := disjoint_sdiff
        have hchi1 : chi Z U = chi D U * chi (Z \ D) U := by
          conv_lhs => rw [hunion]
          exact chi_disjoint_union_left hdisj
        have hchi2 : chi D U = (-1 : ℚ) ^ s := by simp only [chi, inter_comm D U, hs]
        have hchi3 : chi (Z \ D) U = chi (Z \ D) (U \ D) := by
          simp only [chi]
          congr 2
          ext x; simp only [mem_inter, mem_sdiff]; tauto
        rw [hchi1, hchi2, hchi3]
      · have hsd : (symmDiff U D).card ≠ k := fun h => hs (by have := hiff.mp h; omega)
        simp [hUc, hs, hsd]
    · simp [hUc]
  simp only [G_fn]
  simp_rw [hterm, ← sum_filter]
  -- Biject U (with |U|=k, |U ∩ D|=s) with (W, T) ∈ D.powersetCard s ×ˢ (univ \ D).powersetCard (k - s)
  have hbij : ∑ U ∈ univ.filter (fun U : Finset (Fin (2 * k)) => U.card = k ∧ (U ∩ D).card = s),
        (-1 : ℚ) ^ s * chi (Z \ D) (U \ D) =
      ∑ p ∈ D.powersetCard s ×ˢ (univ \ D).powersetCard (k - s), (-1 : ℚ) ^ s * chi (Z \ D) p.2 := by
    refine sum_nbij (fun U => (U ∩ D, U \ D)) (fun U hU => ?_) (fun U₁ _ U₂ _ heq => ?_)
      (fun p hp => ?_) (fun _ _ => rfl)
    · simp only [mem_filter, mem_univ, true_and] at hU
      refine mem_coe.mpr (mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hU.2⟩,
        mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩, ?_⟩⟩)
      rw [card_sdiff, inter_comm, hU.1, hU.2]
    · simp only [Prod.mk.injEq] at heq
      rw [← sdiff_union_inter U₁ D, ← sdiff_union_inter U₂ D, heq.1, heq.2]
    · obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
      obtain ⟨h1sub, h1c⟩ := mem_powersetCard.mp h1
      obtain ⟨h2sub, h2c⟩ := mem_powersetCard.mp h2
      have hdisj : Disjoint p.1 p.2 :=
        disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (h2sub hx2)).2 (h1sub hx1)
      have hsle : s ≤ k := by
        have := card_le_univ D; rw [hD, Fintype.card_fin] at this; omega
      have hcap : (p.1 ∪ p.2) ∩ D = p.1 := by
        ext x; simp only [mem_inter, mem_union]
        have ha : x ∈ p.1 → x ∈ D := fun hx => h1sub hx
        have hb : x ∈ p.2 → x ∉ D := fun hx => (mem_sdiff.mp (h2sub hx)).2
        tauto
      have hsd : (p.1 ∪ p.2) \ D = p.2 := by
        ext x; simp only [mem_sdiff, mem_union]
        have ha : x ∈ p.1 → x ∈ D := fun hx => h1sub hx
        have hb : x ∈ p.2 → x ∉ D := fun hx => (mem_sdiff.mp (h2sub hx)).2
        tauto
      refine ⟨p.1 ∪ p.2, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩), Prod.ext hcap hsd⟩
      · rw [card_union_of_disjoint hdisj, h1c, h2c]; omega
      · rw [hcap, h1c]
  rw [hbij, sum_product]
  have hinner : ∀ W ∈ D.powersetCard s,
      ∑ T ∈ (univ \ D).powersetCard (k - s), (-1 : ℚ) ^ s * chi (Z \ D) T =
      (-1 : ℚ) ^ s * krawSum (2 * k - 2 * s) (k - s) (Z.card - 2 * s) := by
    intro _ _
    rw [← mul_sum]
    have hZDsub : Z \ D ⊆ univ \ D := sdiff_subset_sdiff (subset_univ Z) subset_rfl
    rw [sum_chi_powersetCard hZDsub (k - s), card_sdiff_of_subset (subset_univ D),
        card_univ, Fintype.card_fin, card_sdiff_of_subset hDZ, hD]
  rw [sum_congr rfl hinner, sum_const, card_powersetCard, hD, nsmul_eq_mul]
  ring

/-- Expression of `G_fn (indFn B) Z D` as `∑_{V ∈ Z.powersetCard r} M_Z(V) * χ_D(V)`. -/
lemma G_I_Z_D_eq_sum_M_Z {k r : ℕ} {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) {D Z : Finset (Fin (2 * k))}
    (hDZ : D ⊆ Z) (hZ : Z.card = 2 * r) :
    G_fn (indFn B) Z D = ∑ V ∈ Z.powersetCard r, (M_Z k B Z V : ℚ) * chi D V := by
  simp only [G_fn, indFn]
  have hterm : ∀ U : Finset (Fin (2 * k)),
      (if U ∈ B then (1 : ℚ) else 0) * (if symmDiff U Z ∈ B then 1 else 0) * chi D U =
      if U ∈ B ∧ symmDiff U Z ∈ B then chi D U else 0 := by
    intro U; by_cases h1 : U ∈ B <;> by_cases h2 : symmDiff U Z ∈ B <;> simp [h1, h2]
  simp_rw [hterm, ← sum_filter]
  have hfib : ∑ U ∈ univ.filter (fun U : Finset (Fin (2 * k)) => U ∈ B ∧ symmDiff U Z ∈ B), chi D U =
      ∑ V ∈ Z.powersetCard r,
        ∑ U ∈ (B.filter fun U => symmDiff U Z ∈ B ∧ U ∩ Z = V), chi D U := by
    rw [← sum_fiberwise_of_maps_to (g := fun U => U ∩ Z)]
    · refine sum_congr rfl fun V _ => ?_
      refine sum_congr ?_ fun _ _ => rfl
      ext U; simp only [mem_filter, mem_univ, true_and]; tauto
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU
      have hUc : U.card = k := hB.1 U hU.1
      have hUZc : (symmDiff U Z).card = k := hB.1 _ hU.2
      have hcap := (card_symmDiff_eq_k_iff hUc).mp hUZc
      exact mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩
  rw [hfib]
  refine sum_congr rfl fun V _ => ?_
  have hconst : ∀ U ∈ B.filter (fun U => symmDiff U Z ∈ B ∧ U ∩ Z = V), chi D U = chi D V := by
    intro U hU
    have hUV : U ∩ Z = V := (mem_filter.mp hU).2.2
    simp only [chi]
    have : D ∩ U = D ∩ V := by
      rw [← hUV]
      ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1, h.2, hDZ h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [this]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  rfl

/-- Expression of `G_fn (indFn B) D Z` as `(-1)^s * ∑_{U ∈ B, U ∆ D ∈ B} χ_{Z \ D}(U \ D)`. -/
lemma G_I_D_Z_eq_sum_ext {k s : ℕ} {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) {D Z : Finset (Fin (2 * k))}
    (hDZ : D ⊆ Z) (hD : D.card = 2 * s) :
    G_fn (indFn B) D Z =
      (-1 : ℚ) ^ s * ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Z \ D) (U \ D) := by
  simp only [G_fn, indFn]
  have hterm : ∀ U : Finset (Fin (2 * k)),
      (if U ∈ B then (1 : ℚ) else 0) * (if symmDiff U D ∈ B then 1 else 0) * chi Z U =
      if U ∈ B ∧ symmDiff U D ∈ B then (-1 : ℚ) ^ s * chi (Z \ D) (U \ D) else 0 := by
    intro U
    by_cases hU : U ∈ B ∧ symmDiff U D ∈ B
    · simp only [hU.1, hU.2, and_self, ↓reduceIte, one_mul]
      have hUc : U.card = k := hB.1 U hU.1
      have hUDc : (symmDiff U D).card = k := hB.1 _ hU.2
      have hcap : (U ∩ D).card = s := by
        have := (card_symmDiff_eq_k_iff hUc).mp hUDc; omega
      have hunion : Z = D ∪ (Z \ D) := (union_sdiff_of_subset hDZ).symm
      have hchi1 : chi Z U = chi D U * chi (Z \ D) U := by
        conv_lhs => rw [hunion]; exact chi_disjoint_union_left disjoint_sdiff
      have hchi2 : chi D U = (-1 : ℚ) ^ s := by simp only [chi, inter_comm D U, hcap]
      have hchi3 : chi (Z \ D) U = chi (Z \ D) (U \ D) := by
        simp only [chi]; congr 2; ext x; simp only [mem_inter, mem_sdiff]; tauto
      rw [hchi1, hchi2, hchi3]
    · simp only [hU, ↓reduceIte]
      by_cases h1 : U ∈ B
      · have h2 : symmDiff U D ∉ B := fun h => hU ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  simp_rw [hterm, ← sum_filter, ← mul_sum]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext U; simp only [mem_filter, mem_univ, true_and]

/-- Evenness of the exterior character sum `∑_{U ∈ B, U ∆ D ∈ B} χ_A(U \ D)` when `D ≠ ∅`:
the fixed-point-free involution `U ↦ U ∆ D` preserves `U \ D`. -/
lemma sum_ext_eq_two_mul_int {k : ℕ} {B : Finset (Finset (Fin (2 * k)))}
    {D A : Finset (Fin (2 * k))} (hDne : D ≠ ∅) :
    ∃ K : ℤ,
      ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi A (U \ D) = 2 * (K : ℚ) := by
  have hev := exists_two_mul_sum_of_fpf_invol
    (B.filter fun U => symmDiff U D ∈ B)
    (fun U => symmDiff U D)
    (fun U hU => by
      simp only [mem_filter] at hU ⊢
      exact ⟨hU.2, by simpa [symmDiff_assoc] using hU.1⟩)
    (fun U _ => by simp)
    (fun U _ h => hDne (by
      have h1 : symmDiff U (symmDiff U D) = symmDiff U U := congrArg (symmDiff U) h
      simpa [← symmDiff_assoc] using h1))
    (fun U => chiInt A (U \ D))
    (fun U _ => by
      congr 1
      ext x; simp only [mem_sdiff, Finset.mem_symmDiff]; tauto)
  obtain ⟨K, hK⟩ := hev
  refine ⟨K, ?_⟩
  have hcast : ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi A (U \ D) =
      ((∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chiInt A (U \ D) : ℤ) : ℚ) := by
    push_cast
    exact sum_congr rfl fun U _ => (chiInt_cast A (U \ D)).symm
  rw [hcast, hK]
  push_cast
  ring

end EquidistributionAndInterchange

section TotalIrregularity8And12

/-- Exact sum of `M_Z(V)` over all `r`-subsets `V ⊆ Z` for `|Z| = 2 * r < k` (`k` even). -/
lemma sum_M_Z_exact {k r : ℕ} (hk : 0 < k) (heven : Even k)
    {B : Finset (Finset (Fin (2 * k)))} (hB : IsSteiner (k - 1) k (2 * k) B)
    {Z : Finset (Fin (2 * k))} (hZ : Z.card = 2 * r) (hZlt : 2 * r < k) :
    ∑ V ∈ Z.powersetCard r, (M_Z k B Z V : ℚ) =
      (1 / (k + 1 : ℚ) ^ 2) * ((2 * r).choose r : ℚ) * ((2 * k - 2 * r).choose (k - r) : ℚ) +
      ((k : ℚ) / (k + 1 : ℚ) ^ 2) * krawSum (2 * k) k (2 * r) := by
  have hinter := G_ind_interchange hk heven hB (empty_subset Z) (by simp) (by omega)
  have hLHS : G_fn (indFn B) Z ∅ = ∑ V ∈ Z.powersetCard r, (M_Z k B Z V : ℚ) := by
    rw [G_I_Z_D_eq_sum_M_Z hB (empty_subset Z) hZ]
    refine sum_congr rfl fun V _ => by simp
  have hGH1 : G_fn (hFn k) Z ∅ = ((2 * k - 2 * r).choose (k - r) : ℚ) * ((2 * r).choose r : ℚ) := by
    rw [G_H_Z_D (empty_subset Z) hZ]
    simp only [card_empty, krawSum, min_eq_left (Nat.zero_le r), zero_add, range_one, sum_singleton,
      pow_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
  have hGH2 : G_fn (hFn k) ∅ Z = krawSum (2 * k) k (2 * r) := by
    have := G_H_D_Z (k := k) (s := 0) (empty_subset Z) (by simp)
    simpa [hZ] using this
  -- Evaluate G_fn (indFn B) ∅ Z = walsh (indFn B) Z = (1/(k+1)) * walsh (hFn k) Z = (1/(k+1)) * krawSum (2*k) k (2*r)
  have hGI2 : G_fn (indFn B) ∅ Z = (1 / (k + 1 : ℚ)) * krawSum (2 * k) k (2 * r) := by
    have h1 : G_fn (indFn B) ∅ Z = walsh (indFn B) Z := by
      simp only [G_fn, walsh, indFn]
      refine sum_congr rfl fun U _ => ?_
      have hsd : symmDiff U ∅ = U := by simp
      rw [hsd]
      by_cases hU : U ∈ B <;> simp [hU]
    have h2 : walsh (indFn B) Z = walsh (bFn k B) Z + (1 / (k + 1 : ℚ)) * walsh (hFn k) Z := by
      simp only [walsh, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun U _ => ?_
      simp only [indFn, bFn, hFn]
      by_cases hUc : U.card = k
      · by_cases hUB : U ∈ B
        · simp [hUc, hUB]; ring
        · simp [hUc, hUB]
      · have hnot : U ∉ B := fun h => hUc (hB.1 U h)
        simp [hUc, hnot]
    have h3 : walsh (bFn k B) Z = 0 := by
      rw [walsh_bFn_eq hk heven hB Z]
      simp [bFn, show Z.card ≠ k by omega]
    have h4 : walsh (hFn k) Z = krawSum (2 * k) k (2 * r) := by
      simp only [walsh, hFn]
      have hfilt : ∑ U : Finset (Fin (2 * k)), (if U.card = k then (1 : ℚ) else 0) * chi Z U =
          ∑ U ∈ (univ : Finset (Fin (2 * k))).powersetCard k, chi Z U := by
        have : ∀ U : Finset (Fin (2 * k)), (if U.card = k then (1 : ℚ) else 0) * chi Z U =
            if U ∈ (univ : Finset (Fin (2 * k))).powersetCard k then chi Z U else 0 := by
          intro U; simp [mem_powersetCard]
        simp_rw [this, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext U; simp
      rw [hfilt, sum_chi_powersetCard (subset_univ Z) k, card_univ, Fintype.card_fin, hZ]
    rw [h1, h2, h3, h4, zero_add]
  rw [hLHS, hGH1, hGH2, hGI2] at hinter
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  have hlin : (1 / (k + 1 : ℚ)) - (1 / (k + 1 : ℚ) ^ 2) = (k : ℚ) / (k + 1 : ℚ) ^ 2 := by
    field_simp; ring
  calc ∑ V ∈ Z.powersetCard r, (M_Z k B Z V : ℚ)
      = (1 / (k + 1 : ℚ) ^ 2) * (((2 * k - 2 * r).choose (k - r) : ℚ) * ((2 * r).choose r : ℚ)) +
        ((1 / (k + 1 : ℚ)) - (1 / (k + 1 : ℚ) ^ 2)) * krawSum (2 * k) k (2 * r) := by linarith
    _ = (1 / (k + 1 : ℚ) ^ 2) * ((2 * r).choose r : ℚ) * ((2 * k - 2 * r).choose (k - r) : ℚ) +
        ((k : ℚ) / (k + 1 : ℚ) ^ 2) * krawSum (2 * k) k (2 * r) := by rw [hlin]; ring

/-- Exact sum of `M_Z` for 8-sets (`r = 4`) in any `S(15, 16, 32)`: `660,744`. -/
lemma s15_16_32_sum_M_Z_8 {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {Z : Finset (Fin 32)} (hZ : Z.card = 8) :
    ∑ V ∈ Z.powersetCard 4, (M_Z 16 B Z V : ℚ) = 660744 := by
  have h := sum_M_Z_exact (k := 16) (r := 4) (by omega) ⟨8, rfl⟩ hB hZ (by omega)
  rw [h]
  norm_num [krawSum, Finset.sum_range_succ, Nat.choose]

/-- Exact sum of `M_Z` for 10-sets (`r = 5`) in any `S(15, 16, 32)`: `612,864 = 252 * 2432`. -/
lemma s15_16_32_sum_M_Z_10 {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {Z : Finset (Fin 32)} (hZ : Z.card = 10) :
    ∑ V ∈ Z.powersetCard 5, (M_Z 16 B Z V : ℚ) = 612864 := by
  have h := sum_M_Z_exact (k := 16) (r := 5) (by omega) ⟨8, rfl⟩ hB hZ (by omega)
  rw [h]
  norm_num [krawSum, Finset.sum_range_succ, Nat.choose]

/-- Exact sum of `M_Z` for 12-sets (`r = 6`) in any `S(15, 16, 32)`: `591,888`. -/
lemma s15_16_32_sum_M_Z_12 {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {Z : Finset (Fin 32)} (hZ : Z.card = 12) :
    ∑ V ∈ Z.powersetCard 6, (M_Z 16 B Z V : ℚ) = 591888 := by
  have h := sum_M_Z_exact (k := 16) (r := 6) (by omega) ⟨8, rfl⟩ hB hZ (by omega)
  rw [h]
  norm_num [krawSum, Finset.sum_range_succ, Nat.choose]

/-- Exact sum of `M_Z` for 14-sets (`r = 7`) in any `S(15, 16, 32)`: `576,576 = 3432 * 168`. -/
lemma s15_16_32_sum_M_Z_14 {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {Z : Finset (Fin 32)} (hZ : Z.card = 14) :
    ∑ V ∈ Z.powersetCard 7, (M_Z 16 B Z V : ℚ) = 576576 := by
  have h := sum_M_Z_exact (k := 16) (r := 7) (by omega) ⟨8, rfl⟩ hB hZ (by omega)
  rw [h]
  norm_num [krawSum, Finset.sum_range_succ, Nat.choose]

/-- **Total Irregularity of 8-sets**: in any `S(15, 16, 32)`, EVERY 8-subset is irregular
(since `μ_4 = 660744 / 70 = 47196 / 5 ∉ ℤ`). -/
theorem s15_16_32_all_8sets_irregular {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    (Z : Finset (Fin 32)) (hZ : Z.card = 8) : IsIrregular 16 B Z := by
  by_contra hreg
  unfold IsIrregular at hreg
  push Not at hreg
  rw [hZ] at hreg
  have hne : (Z.powersetCard 4).Nonempty := by
    rw [← card_pos, card_powersetCard, hZ]; decide
  obtain ⟨V₀, hV₀⟩ := hne
  have hconst : ∑ V ∈ Z.powersetCard 4, (M_Z 16 B Z V : ℚ) =
      ((Z.powersetCard 4).card : ℚ) * (M_Z 16 B Z V₀ : ℚ) := by
    rw [sum_congr rfl fun V hV => congrArg Nat.cast (hreg V hV V₀ hV₀), sum_const, nsmul_eq_mul]
  rw [s15_16_32_sum_M_Z_8 hB hZ, card_powersetCard, hZ] at hconst
  have hnat : 70 * M_Z 16 B Z V₀ = 660744 := by
    have h70 : (Nat.choose 8 4 : ℚ) = 70 := by norm_num [Nat.choose]
    rw [h70] at hconst
    exact_mod_cast hconst.symm
  omega

/-- **Total Irregularity of 12-sets**: in any `S(15, 16, 32)`, EVERY 12-subset is irregular
(since `μ_6 = 591888 / 924 = 4484 / 7 ∉ ℤ`). -/
theorem s15_16_32_all_12sets_irregular {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    (Z : Finset (Fin 32)) (hZ : Z.card = 12) : IsIrregular 16 B Z := by
  by_contra hreg
  unfold IsIrregular at hreg
  push Not at hreg
  rw [hZ] at hreg
  have hne : (Z.powersetCard 6).Nonempty := by
    rw [← card_pos, card_powersetCard, hZ]; decide
  obtain ⟨V₀, hV₀⟩ := hne
  have hconst : ∑ V ∈ Z.powersetCard 6, (M_Z 16 B Z V : ℚ) =
      ((Z.powersetCard 6).card : ℚ) * (M_Z 16 B Z V₀ : ℚ) := by
    rw [sum_congr rfl fun V hV => congrArg Nat.cast (hreg V hV V₀ hV₀), sum_const, nsmul_eq_mul]
  rw [s15_16_32_sum_M_Z_12 hB hZ, card_powersetCard, hZ] at hconst
  have hnat : 924 * M_Z 16 B Z V₀ = 591888 := by
    have h924 : (Nat.choose 12 6 : ℚ) = 924 := by norm_num [Nat.choose]
    rw [h924] at hconst
    exact_mod_cast hconst.symm
  omega

end TotalIrregularity8And12

section DescentAndCongruences

/-- **General Pointwise Degree-2 Descent Identity**:
for a ground set `E` of size `2 * m`, a balanced subset `T ⊆ E` of size `m`, and any `B ⊆ E`
of size `d`:
`∑_{P ∈ (E \ B).powersetCard 2} χ_{B ∪ P}(T) = -(m - d) χ_B(T) + ∑_{Q ∈ B.powersetCard 2} χ_{B \ Q}(T)`. -/
lemma sum_chi_ext2_eq {n m d : ℕ} {E T B : Finset (Fin n)}
    (hE : E.card = 2 * m) (hTE : T ⊆ E) (hT : T.card = m) (hBE : B ⊆ E) (hB : B.card = d) :
    ∑ P ∈ (E \ B).powersetCard 2, chi (B ∪ P) T =
      -((m : ℚ) - (d : ℚ)) * chi B T + ∑ Q ∈ B.powersetCard 2, chi (B \ Q) T := by
  let s : Fin n → ℚ := fun x => if x ∈ T then -1 else 1
  have hs_sq : ∀ x, s x * s x = 1 := fun x => by simp only [s]; split_ifs <;> norm_num
  have hsum_E : ∑ x ∈ E, s x = 0 := by
    have hsplit : ∑ x ∈ E, s x = ∑ x ∈ T, (-1 : ℚ) + ∑ x ∈ E \ T, (1 : ℚ) := by
      have hunion : E = T ∪ (E \ T) := (union_sdiff_of_subset hTE).symm
      conv_lhs => rw [hunion]
      rw [sum_union disjoint_sdiff]
      congr 1
      · exact sum_congr rfl fun x hx => by simp [s, hx]
      · exact sum_congr rfl fun x hx => by simp [s, (mem_sdiff.mp hx).2]
    rw [hsplit, sum_const, sum_const, card_sdiff_of_subset hTE, hE, hT]
    have h2m : 2 * m - m = m := by omega
    rw [h2m]
    simp only [nsmul_eq_mul]
    ring
  -- Pair sum identity for any Finset A: 2 * ∑_{P ∈ A.powersetCard 2} chi P T = (∑_{x ∈ A} s x)^2 - A.card
  have hpair_id : ∀ A : Finset (Fin n),
      2 * ∑ P ∈ A.powersetCard 2, chi P T = (∑ x ∈ A, s x) ^ 2 - (A.card : ℚ) := by
    intro A
    have hchi_pair : ∀ x y : Fin n, x ≠ y → chi ({x, y} : Finset (Fin n)) T = s x * s y := by
      intro x y hxy
      have hdisj : Disjoint ({x} : Finset (Fin n)) {y} := disjoint_singleton.mpr hxy
      rw [← union_singleton, union_comm, chi_disjoint_union_left hdisj]
      simp only [chi, s]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · have h1 : ({x} : Finset (Fin n)) ∩ T = {x} := by ext z; simp [hx]
        have h2 : ({y} : Finset (Fin n)) ∩ T = {y} := by ext z; simp [hy]
        simp [hx, hy, h1, h2]
      · have h1 : ({x} : Finset (Fin n)) ∩ T = {x} := by ext z; simp [hx]
        have h2 : ({y} : Finset (Fin n)) ∩ T = ∅ := by ext z; simp [hy]
        simp [hx, hy, h1, h2]
      · have h1 : ({x} : Finset (Fin n)) ∩ T = ∅ := by ext z; simp [hx]
        have h2 : ({y} : Finset (Fin n)) ∩ T = {y} := by ext z; simp [hy]
        simp [hx, hy, h1, h2]
      · have h1 : ({x} : Finset (Fin n)) ∩ T = ∅ := by ext z; simp [hx]
        have h2 : ({y} : Finset (Fin n)) ∩ T = ∅ := by ext z; simp [hy]
        simp [hx, hy, h1, h2]
    have hsq_exp : (∑ x ∈ A, s x) ^ 2 =
        (A.card : ℚ) + ∑ x ∈ A, ∑ y ∈ A.erase x, s x * s y := by
      rw [sq, sum_mul]
      simp_rw [mul_sum]
      have hsplit : ∀ x ∈ A, ∑ y ∈ A, s x * s y = 1 + ∑ y ∈ A.erase x, s x * s y := by
        intro x hx
        rw [← add_sum_erase A (fun y => s x * s y) hx, hs_sq x]
      rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have hdouble : ∑ x ∈ A, ∑ y ∈ A.erase x, s x * s y = 2 * ∑ P ∈ A.powersetCard 2, chi P T := by
      -- Map ordered pairs (x, y) with x ∈ A, y ∈ A.erase x to {x, y} ∈ A.powersetCard 2 (2-to-1)
      let ordPairs := A.biUnion fun x => (A.erase x).image (fun y => (x, y))
      have hord_sum : ∑ x ∈ A, ∑ y ∈ A.erase x, s x * s y =
          ∑ p ∈ ordPairs, s p.1 * s p.2 := by
        rw [sum_biUnion]
        · refine sum_congr rfl fun x _ => ?_
          rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        · intro x₁ _ x₂ _ hne
          rw [Function.onFun, disjoint_left]
          intro p h1 h2
          simp only [mem_image] at h1 h2
          obtain ⟨y₁, _, rfl⟩ := h1
          obtain ⟨y₂, _, hEq⟩ := h2
          exact hne (Prod.mk.inj hEq).1.symm
      rw [hord_sum]
      have hfib : ∑ p ∈ ordPairs, s p.1 * s p.2 =
          ∑ P ∈ A.powersetCard 2, ∑ p ∈ ordPairs.filter (fun p => ({p.1, p.2} : Finset (Fin n)) = P),
            s p.1 * s p.2 := by
        rw [← sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))]
        intro p hp
        simp only [ordPairs, mem_biUnion, mem_image, mem_erase] at hp
        obtain ⟨x, hxA, y, ⟨hyx, hyA⟩, rfl⟩ := hp
        refine mem_powersetCard.mpr ⟨?_, card_pair hyx.symm⟩
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [hfib, mul_sum]
      refine sum_congr rfl fun P hP => ?_
      obtain ⟨hPA, hPcard⟩ := mem_powersetCard.mp hP
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hPcard
      have haA : a ∈ A := hPA (mem_insert_self a {b})
      have hbA : b ∈ A := hPA (mem_insert_of_mem (mem_singleton_self b))
      have hfilt_eq : ordPairs.filter (fun p => ({p.1, p.2} : Finset (Fin n)) = {a, b}) =
          {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [ordPairs, mem_filter, mem_biUnion, mem_image, mem_erase, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨x, _, y, ⟨hyx, _⟩, ⟨rfl, rfl⟩⟩, hset⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
          have hy : y ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hyx
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hyx
        · rintro (h | h)
          · rw [h.1, h.2]; exact ⟨⟨a, haA, b, ⟨hab.symm, hbA⟩, rfl, rfl⟩, rfl⟩
          · rw [h.1, h.2]; exact ⟨⟨b, hbA, a, ⟨hab, haA⟩, rfl, rfl⟩, by ext z; simp [or_comm]⟩
      rw [hfilt_eq, sum_pair (by intro h; exact hab (Prod.mk.inj h).1), hchi_pair a b hab]
      ring
    linarith
  have hS_out : ∑ x ∈ E \ B, s x = -(∑ x ∈ B, s x) := by
    have hunion : E = B ∪ (E \ B) := (union_sdiff_of_subset hBE).symm
    have hsplit : ∑ x ∈ E, s x = ∑ x ∈ B, s x + ∑ x ∈ E \ B, s x := by
      conv_lhs => rw [hunion]; exact sum_union disjoint_sdiff
    linarith
  have h1 := hpair_id (E \ B)
  have h2 := hpair_id B
  rw [hS_out, neg_sq, card_sdiff_of_subset hBE, hE, hB] at h1
  rw [hB] at h2
  have hdiff : ∑ P ∈ (E \ B).powersetCard 2, chi P T =
      ∑ Q ∈ B.powersetCard 2, chi Q T - ((m : ℚ) - (d : ℚ)) := by
    have hsub : ((2 * m - d : ℕ) : ℚ) = 2 * (m : ℚ) - (d : ℚ) := by
      have hdle : d ≤ 2 * m := by
        have := card_le_card hBE; rw [hE, hB] at this; exact this
      rw [Nat.cast_sub hdle, Nat.cast_mul, Nat.cast_ofNat]
    rw [hsub] at h1
    linarith
  have hLHS : ∑ P ∈ (E \ B).powersetCard 2, chi (B ∪ P) T =
      chi B T * ∑ P ∈ (E \ B).powersetCard 2, chi P T := by
    rw [mul_sum]
    refine sum_congr rfl fun P hP => ?_
    have hdisj : Disjoint B P := disjoint_sdiff.mono_right (mem_powersetCard.mp hP).1
    exact chi_disjoint_union_left hdisj
  have hRHS : ∑ Q ∈ B.powersetCard 2, chi (B \ Q) T =
      chi B T * ∑ Q ∈ B.powersetCard 2, chi Q T := by
    rw [mul_sum]
    refine sum_congr rfl fun Q hQ => ?_
    have hQB : Q ⊆ B := (mem_powersetCard.mp hQ).1
    have hsd : B \ Q = symmDiff B Q := by
      ext x; simp only [mem_sdiff, Finset.mem_symmDiff]
      have hqb : x ∈ Q → x ∈ B := fun hx => hQB hx
      tauto
    rw [hsd, chi_symmDiff_left]
  rw [hLHS, hRHS, hdiff]
  ring

/-- Canonical integer degree-4 moment `g_X(D)` on a 10-set `X` (`D ⊆ X, |D| = 4`):
defined via `2 * gInt10 B X D = ∑_{V ∈ X.powersetCard 5} (M_X(V) - 2432) * χ_D(V)`. -/
noncomputable def gInt10 (B : Finset (Finset (Fin 32))) (X D : Finset (Fin 32)) : ℤ :=
  (∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt D V) / 2

/-- Canonical integer degree-6 moment `g_X(D)` on a 14-set `X` (`D ⊆ X, |D| = 6`):
defined via `2 * gInt14 B X D = ∑_{V ∈ X.powersetCard 7} (M_X(V) - 168) * χ_D(V)`. -/
noncomputable def gInt14 (B : Finset (Finset (Fin 32))) (X D : Finset (Fin 32)) : ℤ :=
  (∑ V ∈ X.powersetCard 7, ((M_Z 16 B X V : ℤ) - 168) * chiInt D V) / 2

lemma two_mul_gInt10 {B : Finset (Finset (Fin 32))} {X D : Finset (Fin 32)}
    (hX : X.card = 10) (hDX : D ⊆ X) (hD : Even D.card) :
    2 * gInt10 B X D = ∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt D V := by
  unfold gInt10
  have hev := exists_two_mul_sum_of_fpf_invol
    (X.powersetCard 5)
    (fun V => X \ V)
    (fun V hV => by
      obtain ⟨hVX, hVc⟩ := mem_powersetCard.mp hV
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hVX, hX, hVc]⟩)
    (fun V hV => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hV).1)
    (fun V hV h => by
      obtain ⟨hVX, hVc⟩ := mem_powersetCard.mp hV
      have hne : V.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have : x ∈ X \ V := by rw [h]; exact hx
      exact (mem_sdiff.mp this).2 hx)
    (fun V => ((M_Z 16 B X V : ℤ) - 2432) * chiInt D V)
    (fun V hV => by
      obtain ⟨hVX, -⟩ := mem_powersetCard.mp hV
      rw [M_Z_symm hVX]
      congr 1
      obtain ⟨s, hs⟩ := hD
      have hsum : (D ∩ (X \ V)).card + (D ∩ V).card = 2 * s := by
        have hunion : (D ∩ (X \ V)) ∪ (D ∩ V) = D := by
          ext x; simp only [mem_union, mem_inter, mem_sdiff]
          have hdx : x ∈ D → x ∈ X := fun hx => hDX hx
          tauto
        have hdisj : Disjoint (D ∩ (X \ V)) (D ∩ V) := by
          rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        rw [← card_union_of_disjoint hdisj, hunion, hs]; ring
      simp only [chiInt]
      have hmul : (-1 : ℤ) ^ (D ∩ (X \ V)).card * (-1 : ℤ) ^ (D ∩ V).card = 1 := by
        rw [← pow_add, hsum, pow_mul]; norm_num
      have hsq : (-1 : ℤ) ^ (D ∩ V).card * (-1 : ℤ) ^ (D ∩ V).card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ (D ∩ (X \ V)).card
          = (-1 : ℤ) ^ (D ∩ (X \ V)).card * ((-1 : ℤ) ^ (D ∩ V).card * (-1 : ℤ) ^ (D ∩ V).card) := by
              rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (D ∩ (X \ V)).card * (-1 : ℤ) ^ (D ∩ V).card) * (-1 : ℤ) ^ (D ∩ V).card := by
              rw [mul_assoc]
        _ = (-1 : ℤ) ^ (D ∩ V).card := by rw [hmul, one_mul])
  obtain ⟨K, hK⟩ := hev
  rw [hK, Int.mul_ediv_cancel_left _ (by decide)]

lemma two_mul_gInt14 {B : Finset (Finset (Fin 32))} {X D : Finset (Fin 32)}
    (hX : X.card = 14) (hDX : D ⊆ X) (hD : Even D.card) :
    2 * gInt14 B X D = ∑ V ∈ X.powersetCard 7, ((M_Z 16 B X V : ℤ) - 168) * chiInt D V := by
  unfold gInt14
  have hev := exists_two_mul_sum_of_fpf_invol
    (X.powersetCard 7)
    (fun V => X \ V)
    (fun V hV => by
      obtain ⟨hVX, hVc⟩ := mem_powersetCard.mp hV
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hVX, hX, hVc]⟩)
    (fun V hV => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hV).1)
    (fun V hV h => by
      obtain ⟨hVX, hVc⟩ := mem_powersetCard.mp hV
      have hne : V.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have : x ∈ X \ V := by rw [h]; exact hx
      exact (mem_sdiff.mp this).2 hx)
    (fun V => ((M_Z 16 B X V : ℤ) - 168) * chiInt D V)
    (fun V hV => by
      obtain ⟨hVX, -⟩ := mem_powersetCard.mp hV
      rw [M_Z_symm hVX]
      congr 1
      obtain ⟨s, hs⟩ := hD
      have hsum : (D ∩ (X \ V)).card + (D ∩ V).card = 2 * s := by
        have hunion : (D ∩ (X \ V)) ∪ (D ∩ V) = D := by
          ext x; simp only [mem_union, mem_inter, mem_sdiff]
          have hdx : x ∈ D → x ∈ X := fun hx => hDX hx
          tauto
        have hdisj : Disjoint (D ∩ (X \ V)) (D ∩ V) := by
          rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        rw [← card_union_of_disjoint hdisj, hunion, hs]; ring
      simp only [chiInt]
      have hmul : (-1 : ℤ) ^ (D ∩ (X \ V)).card * (-1 : ℤ) ^ (D ∩ V).card = 1 := by
        rw [← pow_add, hsum, pow_mul]; norm_num
      have hsq : (-1 : ℤ) ^ (D ∩ V).card * (-1 : ℤ) ^ (D ∩ V).card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ (D ∩ (X \ V)).card
          = (-1 : ℤ) ^ (D ∩ (X \ V)).card * ((-1 : ℤ) ^ (D ∩ V).card * (-1 : ℤ) ^ (D ∩ V).card) := by
              rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (D ∩ (X \ V)).card * (-1 : ℤ) ^ (D ∩ V).card) * (-1 : ℤ) ^ (D ∩ V).card := by
              rw [mul_assoc]
        _ = (-1 : ℤ) ^ (D ∩ V).card := by rw [hmul, one_mul])
  obtain ⟨K, hK⟩ := hev
  rw [hK, Int.mul_ediv_cancel_left _ (by decide)]

/-- Regular 10-sets have `gInt10 B X D = 0`. -/
lemma gInt10_eq_zero_of_regular {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X D : Finset (Fin 32)} (hX : X.card = 10) (hreg : ¬ IsIrregular 16 B X) :
    gInt10 B X D = 0 := by
  unfold IsIrregular at hreg
  push Not at hreg
  rw [hX] at hreg
  have hne : (X.powersetCard 5).Nonempty := by rw [← card_pos, card_powersetCard, hX]; decide
  obtain ⟨V₀, hV₀⟩ := hne
  have hsum := s15_16_32_sum_M_Z_10 hB hX
  have hconst : ∑ V ∈ X.powersetCard 5, (M_Z 16 B X V : ℚ) =
      ((X.powersetCard 5).card : ℚ) * (M_Z 16 B X V₀ : ℚ) := by
    rw [sum_congr rfl fun V hV => congrArg Nat.cast (hreg V hV V₀ hV₀), sum_const, nsmul_eq_mul]
  rw [hsum, card_powersetCard, hX] at hconst
  have h2432 : M_Z 16 B X V₀ = 2432 := by
    have h252 : (Nat.choose 10 5 : ℚ) = 252 := by norm_num [Nat.choose]
    rw [h252] at hconst
    have : (252 : ℚ) * (M_Z 16 B X V₀ : ℚ) = 252 * 2432 := by linarith
    have : (M_Z 16 B X V₀ : ℚ) = 2432 := by linarith
    exact_mod_cast this
  unfold gInt10
  have hzero : ∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt D V = 0 := by
    refine sum_eq_zero fun V hV => ?_
    rw [hreg V hV V₀ hV₀, h2432]
    norm_num
  rw [hzero]
  rfl

/-- Regular 14-sets have `gInt14 B X D = 0`. -/
lemma gInt14_eq_zero_of_regular {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X D : Finset (Fin 32)} (hX : X.card = 14) (hreg : ¬ IsIrregular 16 B X) :
    gInt14 B X D = 0 := by
  unfold IsIrregular at hreg
  push Not at hreg
  rw [hX] at hreg
  have hne : (X.powersetCard 7).Nonempty := by rw [← card_pos, card_powersetCard, hX]; decide
  obtain ⟨V₀, hV₀⟩ := hne
  have hsum := s15_16_32_sum_M_Z_14 hB hX
  have hconst : ∑ V ∈ X.powersetCard 7, (M_Z 16 B X V : ℚ) =
      ((X.powersetCard 7).card : ℚ) * (M_Z 16 B X V₀ : ℚ) := by
    rw [sum_congr rfl fun V hV => congrArg Nat.cast (hreg V hV V₀ hV₀), sum_const, nsmul_eq_mul]
  rw [hsum, card_powersetCard, hX] at hconst
  have h168 : M_Z 16 B X V₀ = 168 := by
    have h3432 : (Nat.choose 14 7 : ℚ) = 3432 := by norm_num [Nat.choose]
    rw [h3432] at hconst
    have : (M_Z 16 B X V₀ : ℚ) = 168 := by linarith
    exact_mod_cast this
  unfold gInt14
  have hzero : ∑ V ∈ X.powersetCard 7, ((M_Z 16 B X V : ℤ) - 168) * chiInt D V = 0 := by
    refine sum_eq_zero fun V hV => ?_
    rw [hreg V hV V₀ hV₀, h168]
    norm_num
  rw [hzero]
  rfl

lemma two_gInt10_cast {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X D : Finset (Fin 32)} (hX : X.card = 10) (hDX : D ⊆ X) (hD : D.card = 4) :
    (2 : ℚ) * (gInt10 B X D : ℚ) = G_fn (indFn B) X D - 2432 * krawSum 10 5 4 := by
  have h2 := two_mul_gInt10 (B := B) hX hDX ⟨2, by omega⟩
  have hcast : (2 : ℚ) * (gInt10 B X D : ℚ) =
      ∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℚ) - 2432) * chi D V := by
    have : ((2 * gInt10 B X D : ℤ) : ℚ) =
        ((∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt D V : ℤ) : ℚ) := by
      exact_mod_cast h2
    push_cast at this
    rw [this]
    refine sum_congr rfl fun V _ => by rw [chiInt_cast]
  rw [hcast]
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  rw [← G_I_Z_D_eq_sum_M_Z (k := 16) (r := 5) hB hDX hX, sum_chi_powersetCard hDX 5, hX, hD]

lemma two_gInt14_cast {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X D : Finset (Fin 32)} (hX : X.card = 14) (hDX : D ⊆ X) (hD : D.card = 6) :
    (2 : ℚ) * (gInt14 B X D : ℚ) = G_fn (indFn B) X D - 168 * krawSum 14 7 6 := by
  have h2 := two_mul_gInt14 (B := B) hX hDX ⟨3, by omega⟩
  have hcast : (2 : ℚ) * (gInt14 B X D : ℚ) =
      ∑ V ∈ X.powersetCard 7, ((M_Z 16 B X V : ℚ) - 168) * chi D V := by
    have : ((2 * gInt14 B X D : ℤ) : ℚ) =
        ((∑ V ∈ X.powersetCard 7, ((M_Z 16 B X V : ℤ) - 168) * chiInt D V : ℤ) : ℚ) := by
      exact_mod_cast h2
    push_cast at this
    rw [this]
    refine sum_congr rfl fun V _ => by rw [chiInt_cast]
  rw [hcast]
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  rw [← G_I_Z_D_eq_sum_M_Z (k := 16) (r := 7) hB hDX hX, sum_chi_powersetCard hDX 7, hX, hD]

/-- No two blocks of `S(15, 16, 32)` have symmetric difference of size 2, so `G_I(C, Y) = 0` when `|C| = 2`. -/
lemma G_I_card_two_eq_zero {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {C Y : Finset (Fin 32)} (hC : C.card = 2) :
    G_fn (indFn B) C Y = 0 := by
  simp only [G_fn, indFn]
  refine sum_eq_zero fun U _ => ?_
  by_cases hU : U ∈ B
  · by_cases hUC : symmDiff U C ∈ B
    · exfalso
      have hUc : U.card = 16 := hB.1 U hU
      have hUCc : (symmDiff U C).card = 16 := hB.1 _ hUC
      have hcap : (U ∩ C).card = 1 := by
        have := (card_symmDiff_eq_k_iff (k := 16) hUc).mp hUCc; omega
      have hinter : (U ∩ symmDiff U C).card = 15 := by
        have : U ∩ symmDiff U C = U \ C := by
          ext x; simp only [mem_inter, Finset.mem_symmDiff, mem_sdiff]; tauto
        rw [this, card_sdiff, inter_comm, hUc, hcap]
      have heq := steiner_eq_of_inter_card_ge hB hU hUC (by omega)
      have hC0 : C = ∅ := by
        have := congrArg (symmDiff U) heq
        simpa [← symmDiff_assoc] using this.symm
      rw [hC0] at hC; norm_num at hC
    · simp [hU, hUC]
  · simp [hU]

/-- Exact constant value of `G_fn (indFn B) D (D ∪ C)` for disjoint `|D| = 4`, `|C| = 2`:
equals `-34960` (independent of `D, C`, because degree-2 moments vanish!). -/
lemma G_I_4_6_const {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {D C : Finset (Fin 32)} (hD : D.card = 4) (hC : C.card = 2) (hdisj : Disjoint D C) :
    G_fn (indFn B) D (D ∪ C) = -34960 := by
  set Y := D ∪ C
  have hYc : Y.card = 6 := by rw [card_union_of_disjoint hdisj, hD, hC]
  have hDY : D ⊆ Y := subset_union_left
  have hCY : C ⊆ Y := subset_union_right
  have h1 := G_ind_interchange (k := 16) (by omega) ⟨8, rfl⟩ hB hDY ⟨2, by omega⟩ (by omega)
  have h2 := G_ind_interchange (k := 16) (by omega) ⟨8, rfl⟩ hB hCY ⟨1, by omega⟩ (by omega)
  have h3 := G_I_card_two_eq_zero hB (Y := Y) hC
  -- G_I(Y, D) = -G_I(Y, C) because halves of 6 have odd size 3: chi D V * chi C V = chi Y V = (-1)^3 = -1!
  have hflip : G_fn (indFn B) Y D = -G_fn (indFn B) Y C := by
    rw [G_I_Z_D_eq_sum_M_Z (k := 16) (r := 3) hB hDY hYc,
        G_I_Z_D_eq_sum_M_Z (k := 16) (r := 3) hB hCY hYc, ← sum_neg_distrib]
    refine sum_congr rfl fun V hV => ?_
    obtain ⟨hVY, hVc⟩ := mem_powersetCard.mp hV
    have hmul : chi D V * chi C V = -1 := by
      rw [← chi_disjoint_union_left hdisj]
      change chi Y V = -1
      simp only [chi, inter_eq_right.mpr hVY, hVc]; norm_num
    have hsq : chi C V * chi C V = 1 := by
      simp only [chi, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hch : chi D V = -chi C V := by
      calc chi D V = chi D V * (chi C V * chi C V) := by rw [hsq, mul_one]
        _ = (chi D V * chi C V) * chi C V := by rw [mul_assoc]
        _ = -chi C V := by rw [hmul]; ring
    rw [hch]; ring
  have hGH_YD := G_H_Z_D (k := 16) (r := 3) hDY hYc
  have hGH_DY := G_H_D_Z (k := 16) (s := 2) hDY hD
  have hGH_YC := G_H_Z_D (k := 16) (r := 3) hCY hYc
  have hGH_CY := G_H_D_Z (k := 16) (s := 1) hCY hC
  rw [hD] at hGH_YD
  rw [hYc] at hGH_DY hGH_CY
  rw [hC] at hGH_YC
  rw [h3, hGH_YC, hGH_CY] at h2
  rw [hGH_YD, hGH_DY] at h1
  have hv1 : G_fn (indFn B) Y C = -139840 := by
    norm_num [krawSum, Finset.sum_range_succ, Nat.choose] at h2
    linarith
  rw [hflip, hv1] at h1
  norm_num [krawSum, Finset.sum_range_succ, Nat.choose] at h1
  linarith

/-- **UNCONDITIONAL MOD-5 COVERING CONGRUENCE (NEW)**:
In ANY Steiner system `S(15, 16, 32)`, for EVERY 8-set `R` and EVERY 4-subset `D ⊆ R`:
`∑_{X ⊇ R, |X| = 10} gInt10 B X D ≡ 1 [ZMOD 5]` (in fact `≡ 6 [ZMOD 10]`). -/
theorem s15_16_32_mod5_congruence {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {R D : Finset (Fin 32)} (hR : R.card = 8) (hDR : D ⊆ R) (hD : D.card = 4) :
    (∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10), gInt10 B X D) ≡
      1 [ZMOD 5] := by
  let Bset := R \ D
  have hBc : Bset.card = 4 := by rw [card_sdiff_of_subset hDR, hR, hD]
  have hDB_disj : Disjoint D Bset := disjoint_sdiff
  have hDB_union : D ∪ Bset = R := union_sdiff_of_subset hDR
  -- Step 1: Express each gInt10 B X D via G_I(D, X) using G_ind_interchange!
  have hX_id : ∀ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10),
      (2 : ℚ) * (gInt10 B X D : ℚ) = G_fn (indFn B) D X + 912 := by
    intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    have hDX : D ⊆ X := hDR.trans hX.1
    rw [two_gInt10_cast hB hX.2 hDX hD]
    have hinter := G_ind_interchange (k := 16) (by omega) ⟨8, rfl⟩ hB hDX ⟨2, by omega⟩ (by omega)
    have hGH1 := G_H_Z_D (k := 16) (r := 5) hDX hX.2
    have hGH2 := G_H_D_Z (k := 16) (s := 2) hDX hD
    rw [hD] at hGH1; rw [hX.2] at hGH2
    rw [hGH1, hGH2] at hinter
    norm_num [krawSum, Finset.sum_range_succ, Nat.choose] at hinter ⊢
    linarith
  -- Step 2: Biject X ⊇ R (|X| = 10) with pairs P ∈ ((univ \ D) \ Bset).powersetCard 2!
  have hsum_X : ∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10),
        G_fn (indFn B) D X =
      ∑ P ∈ ((univ \ D) \ Bset).powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset ∪ P) (U \ D) := by
    have hbij : ∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10),
          G_fn (indFn B) D X =
        ∑ P ∈ ((univ \ D) \ Bset).powersetCard 2, G_fn (indFn B) D (R ∪ P) := by
      refine sum_nbij (fun X => X \ R) (fun X hX => ?_) (fun X₁ hX₁ X₂ hX₂ heq => ?_)
        (fun P hP => ?_) (fun X hX => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hX
        refine mem_coe.mpr (mem_powersetCard.mpr ⟨?_, ?_⟩)
        · intro x hx
          have hxR : x ∉ R := (mem_sdiff.mp hx).2
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, fun hxD => hxR (hDR hxD)⟩,
            fun hxB => hxR (sdiff_subset hxB)⟩
        · rw [card_sdiff_of_subset hX.1, hX.2, hR]
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hX₁ hX₂
        have heq' : X₁ \ R = X₂ \ R := heq
        rw [← union_sdiff_of_subset hX₁.1, ← union_sdiff_of_subset hX₂.1, heq']
      · obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp (mem_coe.mp hP)
        have hdisjR : Disjoint R P := by
          rw [disjoint_left]; intro x hxR hxP
          have h1 := mem_sdiff.mp (hPsub hxP)
          have h2 := mem_sdiff.mp h1.1
          rw [← hDB_union, mem_union] at hxR
          rcases hxR with hxD | hxB
          · exact h2.2 hxD
          · exact h1.2 hxB
        refine ⟨R ∪ P, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, subset_union_left, ?_⟩),
          union_sdiff_cancel_left hdisjR⟩
        rw [card_union_of_disjoint hdisjR, hR, hPc]
      · simp only [mem_filter, mem_univ, true_and] at hX
        rw [union_sdiff_of_subset hX.1]
    rw [hbij]
    refine sum_congr rfl fun P hP => ?_
    have hPsub := (mem_powersetCard.mp hP).1
    have hDsub : D ⊆ R ∪ P := hDR.trans subset_union_left
    rw [G_I_D_Z_eq_sum_ext (k := 16) (s := 2) hB hDsub hD]
    have hpow : (-1 : ℚ) ^ 2 = 1 := by norm_num
    rw [hpow, one_mul]
    have hsdiff : (R ∪ P) \ D = Bset ∪ P := by
      ext x
      simp only [mem_sdiff, mem_union, Bset]
      have hp : x ∈ P → x ∉ D := fun hxP => (mem_sdiff.mp (mem_sdiff.mp (hPsub hxP)).1).2
      tauto
    rw [hsdiff]
  -- Step 3: Swap sums and apply pointwise descent sum_chi_ext2_eq (m = 14, d = 4 => -(14 - 4) = -10)!
  have hdesc : ∑ P ∈ ((univ \ D) \ Bset).powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset ∪ P) (U \ D) =
      -10 * (∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi Bset (U \ D)) +
      ∑ Q ∈ Bset.powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset \ Q) (U \ D) := by
    rw [sum_comm]
    have hinner : ∀ U ∈ B.filter (fun U => symmDiff U D ∈ B),
        ∑ P ∈ ((univ \ D) \ Bset).powersetCard 2, chi (Bset ∪ P) (U \ D) =
        -10 * chi Bset (U \ D) + ∑ Q ∈ Bset.powersetCard 2, chi (Bset \ Q) (U \ D) := by
      intro U hU
      obtain ⟨hUB, hUDB⟩ := mem_filter.mp hU
      have hUc : U.card = 16 := hB.1 U hUB
      have hcap : (U ∩ D).card = 2 := by
        have := (card_symmDiff_eq_k_iff (k := 16) hUc).mp (hB.1 _ hUDB); omega
      have hTsub : U \ D ⊆ univ \ D := sdiff_subset_sdiff (subset_univ U) subset_rfl
      have hTc : (U \ D).card = 14 := by rw [card_sdiff, inter_comm, hUc, hcap]
      have hEcard : (univ \ D : Finset (Fin 32)).card = 2 * 14 := by
        rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hD]
      have hBsub : Bset ⊆ univ \ D := sdiff_subset_sdiff (subset_univ R) subset_rfl
      have hd := sum_chi_ext2_eq hEcard hTsub hTc hBsub hBc
      rw [hd]; ring
    rw [sum_congr rfl hinner, sum_add_distrib, ← mul_sum, sum_comm]
  -- Step 4: Evaluate the Q-sum using G_I_4_6_const!
  have hQ_sum : ∑ Q ∈ Bset.powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset \ Q) (U \ D) = 6 * (-34960) := by
    have hterm : ∀ Q ∈ Bset.powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset \ Q) (U \ D) = -34960 := by
      intro Q hQ
      obtain ⟨hQB, hQc⟩ := mem_powersetCard.mp hQ
      set C := Bset \ Q
      have hCc : C.card = 2 := by rw [card_sdiff_of_subset hQB, hBc, hQc]
      have hdisjDC : Disjoint D C := hDB_disj.mono_right sdiff_subset
      have hgi := G_I_D_Z_eq_sum_ext (k := 16) (s := 2) hB (subset_union_left (s₁ := D) (s₂ := C)) hD
      have hpow : (-1 : ℚ) ^ 2 = 1 := by norm_num
      rw [hpow, one_mul, union_sdiff_cancel_left hdisjDC] at hgi
      rw [← hgi, G_I_4_6_const hB hD hCc hdisjDC]
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, hBc, nsmul_eq_mul]
    norm_num [Nat.choose]
  -- Step 5: Put it all together and use evenness of ∑_U chi Bset (U \ D) = 2 * K!
  obtain ⟨K, hK⟩ := sum_ext_eq_two_mul_int (k := 16) (B := B) (D := D) (A := Bset)
    (by intro h; rw [h] at hD; norm_num at hD)
  have hcount : (univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10)).card = 276 := by
    have hbij : (univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10)).card =
        ((univ \ R).powersetCard 2).card := by
      refine card_nbij (fun X => X \ R) (fun X hX => ?_) (fun X₁ hX₁ X₂ hX₂ heq => ?_) (fun P hP => ?_)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hX
        exact mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ X) subset_rfl,
          by rw [card_sdiff_of_subset hX.1, hX.2, hR]⟩)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hX₁ hX₂
        have heq' : X₁ \ R = X₂ \ R := heq
        rw [← union_sdiff_of_subset hX₁.1, ← union_sdiff_of_subset hX₂.1, heq']
      · obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp (mem_coe.mp hP)
        have hdisj : Disjoint R P := disjoint_sdiff.mono_right hPsub
        refine ⟨R ∪ P, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, subset_union_left, ?_⟩),
          union_sdiff_cancel_left hdisj⟩
        rw [card_union_of_disjoint hdisj, hR, hPc]
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR]
    norm_num [Nat.choose]
  have htotalQ : (2 : ℚ) * ((∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10),
        gInt10 B X D : ℤ) : ℚ) = -20 * (K : ℚ) + 41952 := by
    push_cast
    rw [mul_sum, sum_congr rfl hX_id, sum_add_distrib, sum_const, hcount, nsmul_eq_mul,
        hsum_X, hdesc, hQ_sum, hK]
    ring
  have htotalZ : (∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10), gInt10 B X D) =
      -10 * K + 20976 := by
    have : ((∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10), gInt10 B X D : ℤ) : ℚ) =
        ((-10 * K + 20976 : ℤ) : ℚ) := by
      push_cast at htotalQ ⊢
      linarith
    exact_mod_cast this
  rw [htotalZ]
  change (-10 * K + 20976) % 5 = 1 % 5
  omega

/-- **INDEPENDENT PURE-KERNEL VERIFICATION OF CASIBUS (`/submission/6ww239`) MOD-7 CONGRUENCE (2)**:
In ANY Steiner system `S(15, 16, 32)`, for EVERY 12-set `R` and EVERY 6-subset `D ⊆ R`:
`∑_{X ⊇ R, |X| = 14} gInt14 B X D ≡ 2 - ∑_{O ∈ (R \ D).powersetCard 2} gInt10 B (R \ O) (R \ (D ∪ O)) [ZMOD 7]`. -/
theorem s15_16_32_casibus_mod7_congruence {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {R D : Finset (Fin 32)} (hR : R.card = 12) (hDR : D ⊆ R) (hD : D.card = 6) :
    (∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14), gInt14 B X D) ≡
      2 - ∑ O ∈ (R \ D).powersetCard 2, gInt10 B (R \ O) (R \ (D ∪ O)) [ZMOD 7] := by
  let Bset := R \ D
  have hBc : Bset.card = 6 := by rw [card_sdiff_of_subset hDR, hR, hD]
  have hDB_disj : Disjoint D Bset := disjoint_sdiff
  have hDB_union : D ∪ Bset = R := union_sdiff_of_subset hDR
  -- Step 1: Express 2 * gInt14 B X D in terms of G_I(D, X)
  have hX_id : ∀ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14),
      (2 : ℚ) * (gInt14 B X D : ℚ) = G_fn (indFn B) D X + 320 := by
    intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    have hDX : D ⊆ X := hDR.trans hX.1
    rw [two_gInt14_cast hB hX.2 hDX hD]
    have hinter := G_ind_interchange (k := 16) (by omega) ⟨8, rfl⟩ hB hDX ⟨3, by omega⟩ (by omega)
    have hGH1 := G_H_Z_D (k := 16) (r := 7) hDX hX.2
    have hGH2 := G_H_D_Z (k := 16) (s := 3) hDX hD
    rw [hD] at hGH1; rw [hX.2] at hGH2
    rw [hGH1, hGH2] at hinter
    norm_num [krawSum, Finset.sum_range_succ, Nat.choose] at hinter ⊢
    linarith
  -- Step 2: For each pair O ⊆ Bset (|O|=2), express G_I(D, R \ O) in terms of gInt10 B (R \ O) (Bset \ O)!
  have hO_id : ∀ O ∈ Bset.powersetCard 2,
      G_fn (indFn B) D (R \ O) = -2 * (gInt10 B (R \ O) (R \ (D ∪ O)) : ℚ) - 3648 := by
    intro O hO
    obtain ⟨hOB, hOc⟩ := mem_powersetCard.mp hO
    have hOR : O ⊆ R := hOB.trans sdiff_subset
    have hDO_disj : Disjoint D O := hDB_disj.mono_right hOB
    set Y := R \ O
    set C := R \ (D ∪ O)
    have hYc : Y.card = 10 := by rw [card_sdiff_of_subset hOR, hR, hOc]
    have hDY : D ⊆ Y := fun x hxD => mem_sdiff.mpr ⟨hDR hxD, fun hxO => disjoint_left.mp hDO_disj hxD hxO⟩
    have hCY : C ⊆ Y := sdiff_subset_sdiff subset_rfl subset_union_right
    have hCc : C.card = 4 := by
      rw [card_sdiff_of_subset (union_subset hDR hOR), card_union_of_disjoint hDO_disj, hR, hD, hOc]
    have hDC_disj : Disjoint D C := by
      rw [disjoint_left]; intro x hxD hxC; exact (mem_sdiff.mp hxC).2 (mem_union_left O hxD)
    have hDC_union : D ∪ C = Y := by
      ext x
      simp only [mem_union, C, Y, mem_sdiff]
      have hdr : x ∈ D → x ∈ R := fun h => hDR h
      have hdo : x ∈ D → x ∉ O := fun h => disjoint_left.mp hDO_disj h
      tauto
    -- G_I(Y, D) = -G_I(Y, C) because halves of 10 have odd size 5!
    have hflip : G_fn (indFn B) Y D = -G_fn (indFn B) Y C := by
      rw [G_I_Z_D_eq_sum_M_Z (k := 16) (r := 5) hB hDY hYc,
          G_I_Z_D_eq_sum_M_Z (k := 16) (r := 5) hB hCY hYc, ← sum_neg_distrib]
      refine sum_congr rfl fun V hV => ?_
      obtain ⟨hVY, hVc⟩ := mem_powersetCard.mp hV
      have hmul : chi D V * chi C V = -1 := by
        rw [← chi_disjoint_union_left hDC_disj, hDC_union]
        simp only [chi, inter_eq_right.mpr hVY, hVc]; norm_num
      have hsq : chi C V * chi C V = 1 := by
        simp only [chi, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hch : chi D V = -chi C V := by
        calc chi D V = chi D V * (chi C V * chi C V) := by rw [hsq, mul_one]
          _ = (chi D V * chi C V) * chi C V := by rw [mul_assoc]
          _ = -chi C V := by rw [hmul]; ring
      rw [hch]; ring
    have hinter := G_ind_interchange (k := 16) (by omega) ⟨8, rfl⟩ hB hDY ⟨3, by omega⟩ (by omega)
    have hGH1 := G_H_Z_D (k := 16) (r := 5) hDY hYc
    have hGH2 := G_H_D_Z (k := 16) (s := 3) hDY hD
    rw [hD] at hGH1; rw [hYc] at hGH2
    rw [hGH1, hGH2] at hinter
    have hg10 := two_gInt10_cast hB hYc hCY hCc
    rw [hflip] at hinter
    norm_num [krawSum, Finset.sum_range_succ, Nat.choose] at hinter hg10 ⊢
    linarith
  -- Step 3: Biject X ⊇ R (|X| = 14) with P ∈ ((univ \ D) \ Bset).powersetCard 2 and apply descent (m=13, d=6 => -7)!
  have hsum_X : ∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14),
        G_fn (indFn B) D X =
      -∑ P ∈ ((univ \ D) \ Bset).powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset ∪ P) (U \ D) := by
    have hbij : ∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14),
          G_fn (indFn B) D X =
        ∑ P ∈ ((univ \ D) \ Bset).powersetCard 2, G_fn (indFn B) D (R ∪ P) := by
      refine sum_nbij (fun X => X \ R) (fun X hX => ?_) (fun X₁ hX₁ X₂ hX₂ heq => ?_)
        (fun P hP => ?_) (fun X hX => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hX
        refine mem_coe.mpr (mem_powersetCard.mpr ⟨?_, ?_⟩)
        · intro x hx
          have hxR : x ∉ R := (mem_sdiff.mp hx).2
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, fun hxD => hxR (hDR hxD)⟩,
            fun hxB => hxR (sdiff_subset hxB)⟩
        · rw [card_sdiff_of_subset hX.1, hX.2, hR]
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hX₁ hX₂
        have heq' : X₁ \ R = X₂ \ R := heq
        rw [← union_sdiff_of_subset hX₁.1, ← union_sdiff_of_subset hX₂.1, heq']
      · obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp (mem_coe.mp hP)
        have hdisjR : Disjoint R P := by
          rw [disjoint_left]; intro x hxR hxP
          have h1 := mem_sdiff.mp (hPsub hxP)
          have h2 := mem_sdiff.mp h1.1
          rw [← hDB_union, mem_union] at hxR
          rcases hxR with hxD | hxB
          · exact h2.2 hxD
          · exact h1.2 hxB
        refine ⟨R ∪ P, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, subset_union_left, ?_⟩),
          union_sdiff_cancel_left hdisjR⟩
        rw [card_union_of_disjoint hdisjR, hR, hPc]
      · simp only [mem_filter, mem_univ, true_and] at hX
        rw [union_sdiff_of_subset hX.1]
    rw [hbij, ← sum_neg_distrib]
    refine sum_congr rfl fun P hP => ?_
    have hPsub := (mem_powersetCard.mp hP).1
    rw [G_I_D_Z_eq_sum_ext (k := 16) (s := 3) hB (hDR.trans subset_union_left) hD]
    have hpow : (-1 : ℚ) ^ 3 = -1 := by norm_num
    rw [hpow, neg_one_mul]
    congr 1
    have hsdiff : (R ∪ P) \ D = Bset ∪ P := by
      ext x; simp only [mem_sdiff, mem_union, Bset]
      have hp : x ∈ P → x ∉ D := fun hxP => (mem_sdiff.mp (mem_sdiff.mp (hPsub hxP)).1).2
      tauto
    rw [hsdiff]
  have hdesc : ∑ P ∈ ((univ \ D) \ Bset).powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset ∪ P) (U \ D) =
      -7 * (∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi Bset (U \ D)) +
      ∑ O ∈ Bset.powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset \ O) (U \ D) := by
    rw [sum_comm]
    have hinner : ∀ U ∈ B.filter (fun U => symmDiff U D ∈ B),
        ∑ P ∈ ((univ \ D) \ Bset).powersetCard 2, chi (Bset ∪ P) (U \ D) =
        -7 * chi Bset (U \ D) + ∑ O ∈ Bset.powersetCard 2, chi (Bset \ O) (U \ D) := by
      intro U hU
      obtain ⟨hUB, hUDB⟩ := mem_filter.mp hU
      have hUc : U.card = 16 := hB.1 U hUB
      have hcap : (U ∩ D).card = 3 := by
        have := (card_symmDiff_eq_k_iff (k := 16) hUc).mp (hB.1 _ hUDB); omega
      have hTsub : U \ D ⊆ univ \ D := sdiff_subset_sdiff (subset_univ U) subset_rfl
      have hTc : (U \ D).card = 13 := by rw [card_sdiff, inter_comm, hUc, hcap]
      have hEcard : (univ \ D : Finset (Fin 32)).card = 2 * 13 := by
        rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hD]
      have hBsub : Bset ⊆ univ \ D := sdiff_subset_sdiff (subset_univ R) subset_rfl
      have hd := sum_chi_ext2_eq hEcard hTsub hTc hBsub hBc
      rw [hd]; ring
    rw [sum_congr rfl hinner, sum_add_distrib, ← mul_sum, sum_comm]
  have hO_link : ∑ O ∈ Bset.powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset \ O) (U \ D) =
      2 * ((∑ O ∈ Bset.powersetCard 2, gInt10 B (R \ O) (R \ (D ∪ O)) : ℤ) : ℚ) + 15 * 3648 := by
    push_cast
    have hterm : ∀ O ∈ Bset.powersetCard 2,
        ∑ U ∈ B.filter (fun U => symmDiff U D ∈ B), chi (Bset \ O) (U \ D) =
        2 * (gInt10 B (R \ O) (R \ (D ∪ O)) : ℚ) + 3648 := by
      intro O hO
      obtain ⟨hOB, -⟩ := mem_powersetCard.mp hO
      have hDO_disj : Disjoint D O := hDB_disj.mono_right hOB
      have hDY : D ⊆ R \ O := fun x hxD => mem_sdiff.mpr ⟨hDR hxD, fun hxO => disjoint_left.mp hDO_disj hxD hxO⟩
      have hgi := G_I_D_Z_eq_sum_ext (k := 16) (s := 3) hB hDY hD
      have hpow : (-1 : ℚ) ^ 3 = -1 := by norm_num
      rw [hpow, neg_one_mul] at hgi
      have hsdiff : (R \ O) \ D = Bset \ O := by
        ext x; simp only [mem_sdiff, Bset]; tauto
      rw [hsdiff] at hgi
      have ho := hO_id O hO
      linarith
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_const, card_powersetCard, hBc, nsmul_eq_mul]
    norm_num [Nat.choose]
  obtain ⟨K, hK⟩ := sum_ext_eq_two_mul_int (k := 16) (B := B) (D := D) (A := Bset)
    (by intro h; rw [h] at hD; norm_num at hD)
  have hcount : (univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14)).card = 190 := by
    have hbij : (univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14)).card =
        ((univ \ R).powersetCard 2).card := by
      refine card_nbij (fun X => X \ R) (fun X hX => ?_) (fun X₁ hX₁ X₂ hX₂ heq => ?_) (fun P hP => ?_)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hX
        exact mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ X) subset_rfl,
          by rw [card_sdiff_of_subset hX.1, hX.2, hR]⟩)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hX₁ hX₂
        have heq' : X₁ \ R = X₂ \ R := heq
        rw [← union_sdiff_of_subset hX₁.1, ← union_sdiff_of_subset hX₂.1, heq']
      · obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp (mem_coe.mp hP)
        have hdisj : Disjoint R P := disjoint_sdiff.mono_right hPsub
        refine ⟨R ∪ P, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, subset_union_left, ?_⟩),
          union_sdiff_cancel_left hdisj⟩
        rw [card_union_of_disjoint hdisj, hR, hPc]
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR]
    norm_num [Nat.choose]
  have htotalQ : (2 : ℚ) * ((∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14),
        gInt14 B X D : ℤ) : ℚ) =
      14 * (K : ℚ) - 2 * ((∑ O ∈ Bset.powersetCard 2, gInt10 B (R \ O) (R \ (D ∪ O)) : ℤ) : ℚ) + 6080 := by
    push_cast at hO_link ⊢
    rw [mul_sum, sum_congr rfl hX_id, sum_add_distrib, sum_const, hcount, nsmul_eq_mul,
        hsum_X, hdesc, hO_link, hK]
    ring
  have htotalZ : (∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14), gInt14 B X D) =
      7 * K - (∑ O ∈ Bset.powersetCard 2, gInt10 B (R \ O) (R \ (D ∪ O))) + 3040 := by
    have : ((∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 14), gInt14 B X D : ℤ) : ℚ) =
        ((7 * K - (∑ O ∈ Bset.powersetCard 2, gInt10 B (R \ O) (R \ (D ∪ O))) + 3040 : ℤ) : ℚ) := by
      push_cast at htotalQ ⊢
      linarith
    exact_mod_cast this
  rw [htotalZ]
  change (7 * K - ∑ O ∈ Bset.powersetCard 2, gInt10 B (R \ O) (R \ (D ∪ O)) + 3040) % 7 =
    (2 - ∑ O ∈ Bset.powersetCard 2, gInt10 B (R \ O) (R \ (D ∪ O))) % 7
  omega

end DescentAndCongruences

section HarmonicBoundN10

/-- Degree-2 moment vanishes on any 10-set `X` in `S(15, 16, 32)`. -/
lemma sum_M_Z_chi_pair_eq_zero {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X P : Finset (Fin 32)} (hX : X.card = 10) (hPX : P ⊆ X) (hP : P.card = 2) :
    ∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt P V = 0 := by
  have hQ : (∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℚ) - 2432) * chi P V) = 0 := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [← G_I_Z_D_eq_sum_M_Z (k := 16) (r := 5) hB hPX hX, sum_chi_powersetCard hPX 5, hX, hP]
    have hinter := G_ind_interchange (k := 16) (by omega) ⟨8, rfl⟩ hB hPX ⟨1, by omega⟩ (by omega)
    have h0 := G_I_card_two_eq_zero hB (Y := X) hP
    have hGH1 := G_H_Z_D (k := 16) (r := 5) hPX hX
    have hGH2 := G_H_D_Z (k := 16) (s := 1) hPX hP
    rw [hP] at hGH1; rw [hX] at hGH2
    rw [h0, hGH1, hGH2] at hinter
    norm_num [krawSum, Finset.sum_range_succ, Nat.choose] at hinter ⊢
    linarith
  have hcast : ((∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt P V : ℤ) : ℚ) = 0 := by
    push_cast
    rw [← hQ]
    exact sum_congr rfl fun V _ => by rw [chiInt_cast]
  exact_mod_cast hcast

/-- **Harmonicity of `gInt10`**: for any 10-set `X` and any 3-subset `T ⊆ X`,
`∑_{y ∈ X \ T} gInt10 B X (insert y T) = 0`. -/
lemma gInt10_harmonic {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X T : Finset (Fin 32)} (hX : X.card = 10) (hTX : T ⊆ X) (hT : T.card = 3) :
    ∑ y ∈ X \ T, gInt10 B X (insert y T) = 0 := by
  suffices h2 : 2 * ∑ y ∈ X \ T, gInt10 B X (insert y T) = 0 by omega
  rw [mul_sum]
  have hrew : ∑ y ∈ X \ T, 2 * gInt10 B X (insert y T) =
      ∑ y ∈ X \ T, ∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt (insert y T) V := by
    refine sum_congr rfl fun y hy => ?_
    have hyX : y ∈ X := (mem_sdiff.mp hy).1
    have hyT : y ∉ T := (mem_sdiff.mp hy).2
    have hcard : (insert y T).card = 4 := by rw [card_insert_of_notMem hyT, hT]
    exact two_mul_gInt10 hX (insert_subset hyX hTX) ⟨2, by omega⟩
  rw [hrew, sum_comm]
  -- Pointwise for each 5-subset V ⊆ X: ∑_{y ∈ X \ T} chiInt (insert y T) V = -∑_{x ∈ T} chiInt (T.erase x) V!
  have hpoint : ∀ V ∈ X.powersetCard 5,
      ∑ y ∈ X \ T, chiInt (insert y T) V = -∑ x ∈ T, chiInt (T.erase x) V := by
    intro V hV
    obtain ⟨hVX, hVc⟩ := mem_powersetCard.mp hV
    let s : Fin 32 → ℤ := fun z => if z ∈ V then -1 else 1
    have hsumX : ∑ z ∈ X, s z = 0 := by
      have hunion : X = V ∪ (X \ V) := (union_sdiff_of_subset hVX).symm
      have hsp : ∑ z ∈ X, s z = ∑ z ∈ V, (-1 : ℤ) + ∑ z ∈ X \ V, (1 : ℤ) := by
        conv_lhs => rw [hunion]
        rw [sum_union disjoint_sdiff]
        congr 1
        · exact sum_congr rfl fun z hz => by simp [s, hz]
        · exact sum_congr rfl fun z hz => by simp [s, (mem_sdiff.mp hz).2]
      rw [hsp, sum_const, sum_const, card_sdiff_of_subset hVX, hX, hVc]
      norm_num
    have hsum_out : ∑ y ∈ X \ T, s y = -(∑ x ∈ T, s x) := by
      have hunion : X = T ∪ (X \ T) := (union_sdiff_of_subset hTX).symm
      have hsp : ∑ z ∈ X, s z = ∑ x ∈ T, s x + ∑ y ∈ X \ T, s y := by
        conv_lhs => rw [hunion]; exact sum_union disjoint_sdiff
      linarith
    have hins : ∀ y ∈ X \ T, chiInt (insert y T) V = chiInt T V * s y := by
      intro y hy
      have hyT : y ∉ T := (mem_sdiff.mp hy).2
      simp only [chiInt, s]
      by_cases hyV : y ∈ V
      · have : insert y T ∩ V = insert y (T ∩ V) := by
          ext z; simp only [mem_inter, mem_insert]
          have hzy : z = y → z ∈ V := fun h => h ▸ hyV
          tauto
        rw [this, card_insert_of_notMem (fun h => hyT (mem_inter.mp h).1), pow_succ]
        simp [hyV]
      · have : insert y T ∩ V = T ∩ V := by
          ext z; simp only [mem_inter, mem_insert]
          have hzy : z = y → z ∉ V := fun h => h ▸ hyV
          tauto
        rw [this]
        simp [hyV]
    have herase : ∀ x ∈ T, chiInt (T.erase x) V = chiInt T V * s x := by
      intro x hx
      simp only [chiInt, s]
      by_cases hxV : x ∈ V
      · have h1 : T ∩ V = insert x (T.erase x ∩ V) := by
          ext z; simp only [mem_inter, mem_insert, mem_erase]
          have hzx : z = x → z ∈ T ∧ z ∈ V := fun h => ⟨h ▸ hx, h ▸ hxV⟩
          tauto
        rw [h1, card_insert_of_notMem (by simp), pow_succ]
        simp [hxV]
      · have : T.erase x ∩ V = T ∩ V := by
          ext z; simp only [mem_inter, mem_erase]; exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hzx => hxV (hzx ▸ h.2), h.1⟩, h.2⟩⟩
        rw [this]
        simp [hxV]
    rw [sum_congr rfl hins, ← mul_sum, hsum_out, sum_congr rfl herase, ← mul_sum]
    ring
  have hstep : ∑ V ∈ X.powersetCard 5,
        ∑ y ∈ X \ T, ((M_Z 16 B X V : ℤ) - 2432) * chiInt (insert y T) V =
      -∑ x ∈ T, ∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt (T.erase x) V := by
    have h1 : ∀ V ∈ X.powersetCard 5,
        ∑ y ∈ X \ T, ((M_Z 16 B X V : ℤ) - 2432) * chiInt (insert y T) V =
        -∑ x ∈ T, ((M_Z 16 B X V : ℤ) - 2432) * chiInt (T.erase x) V := by
      intro V hV
      rw [← mul_sum, hpoint V hV, mul_neg, mul_sum]
    rw [sum_congr rfl h1, sum_neg_distrib, sum_comm]
  rw [hstep]
  have hzero : ∑ x ∈ T, ∑ V ∈ X.powersetCard 5, ((M_Z 16 B X V : ℤ) - 2432) * chiInt (T.erase x) V = 0 := by
    refine sum_eq_zero fun x hx => ?_
    exact sum_M_Z_chi_pair_eq_zero hB hX ((erase_subset x T).trans hTX)
      (by rw [card_erase_of_mem hx, hT])
  rw [hzero, neg_zero]

/-- Set of irregular 10-sets of `B`. -/
noncomputable def irreg10Sets (B : Finset (Finset (Fin 32))) : Finset (Finset (Fin 32)) :=
  univ.filter fun X : Finset (Fin 32) => X.card = 10 ∧ IsIrregular 16 B X

/-- Covering multiplicity `m(R)` of an 8-set `R` by irregular 10-sets. -/
noncomputable def covMult8 (B : Finset (Finset (Fin 32))) (R : Finset (Fin 32)) : ℕ :=
  ((irreg10Sets B).filter (R ⊆ ·)).card

/-- **Universal 8-set Covering Lemma**: in any `S(15, 16, 32)`, EVERY 8-set `R` lies in
at least one irregular 10-set (`covMult8 B R ≥ 1`). -/
theorem s15_16_32_every_8set_covered {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {R : Finset (Fin 32)} (hR : R.card = 8) : 1 ≤ covMult8 B R := by
  by_contra h0
  have hzero : covMult8 B R = 0 := by omega
  obtain ⟨D, hDR, hD⟩ := exists_subset_card_eq (s := R) (n := 4) (by omega)
  have hcong := s15_16_32_mod5_congruence hB hR hDR hD
  have hsum0 : ∑ X ∈ univ.filter (fun X : Finset (Fin 32) => R ⊆ X ∧ X.card = 10), gInt10 B X D = 0 := by
    refine sum_eq_zero fun X hX => ?_
    simp only [mem_filter, mem_univ, true_and] at hX
    have hreg : ¬ IsIrregular 16 B X := by
      intro hirr
      have hmem : X ∈ (irreg10Sets B).filter (R ⊆ ·) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ X, hX.2, hirr⟩, hX.1⟩
      have : 0 < covMult8 B R := card_pos.mpr ⟨X, hmem⟩
      omega
    exact gInt10_eq_zero_of_regular hB hX.2 hreg
  rw [hsum0] at hcong
  exact absurd hcong (by decide)

/-- If an 8-subset `R = X \ P` (`|P| = 2`) of a 10-set `X ∈ irreg10Sets B` is uniquely covered
(`covMult8 B (X \ P) = 1`), then `gInt10 B X D ≡ 1 [ZMOD 5]` for every 4-subset `D ⊆ X \ P`. -/
lemma simple_pair_const_mod5 {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X P : Finset (Fin 32)} (hX : X ∈ irreg10Sets B) (hPX : P ⊆ X) (hP : P.card = 2)
    (huniq : covMult8 B (X \ P) = 1) {D : Finset (Fin 32)} (hDsub : D ⊆ X \ P) (hD : D.card = 4) :
    gInt10 B X D ≡ 1 [ZMOD 5] := by
  have hXc : X.card = 10 := (mem_filter.mp hX).2.1
  have hRc : (X \ P).card = 8 := by rw [card_sdiff_of_subset hPX, hXc, hP]
  have hcong := s15_16_32_mod5_congruence hB hRc hDsub hD
  have hsum_eq : ∑ Y ∈ univ.filter (fun Y : Finset (Fin 32) => X \ P ⊆ Y ∧ Y.card = 10), gInt10 B Y D =
      gInt10 B X D := by
    rw [sum_eq_single X]
    · intro Y hY hYX
      simp only [mem_filter, mem_univ, true_and] at hY
      have hreg : ¬ IsIrregular 16 B Y := by
        intro hirr
        have hXmem : X ∈ (irreg10Sets B).filter (X \ P ⊆ ·) :=
          mem_filter.mpr ⟨hX, sdiff_subset⟩
        have hYmem : Y ∈ (irreg10Sets B).filter (X \ P ⊆ ·) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ Y, hY.2, hirr⟩, hY.1⟩
        have h2 : 2 ≤ covMult8 B (X \ P) := by
          have : ({X, Y} : Finset _) ⊆ (irreg10Sets B).filter (X \ P ⊆ ·) := by
            intro Z hZ; simp only [mem_insert, mem_singleton] at hZ
            rcases hZ with rfl | rfl <;> assumption
          have hc := card_le_card this
          rw [card_pair (Ne.symm hYX)] at hc
          exact hc
        omega
      exact gInt10_eq_zero_of_regular hB hY.2 hreg
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ X, sdiff_subset, hXc⟩) hnot
  rwa [hsum_eq] at hcong

/-- Key `𝔽_5` harmonicity lemma for a simple pair `P = {a, b} ⊆ X`:
(1) for every 3-subset `T ⊆ X \ {a, b}`, `g_X(T ∪ {a}) + g_X(T ∪ {b}) ≡ 0 [ZMOD 5]`;
(2) for every 2-subset `U ⊆ X \ {a, b}`, `g_X(U ∪ {a, b}) ≡ 0 [ZMOD 5]`. -/
lemma simple_pair_harmonic_conseq {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X : Finset (Fin 32)} (hX : X ∈ irreg10Sets B) {a b : Fin 32}
    (haX : a ∈ X) (hbX : b ∈ X) (hab : a ≠ b)
    (huniq : covMult8 B (X \ {a, b}) = 1) :
    (∀ T : Finset (Fin 32), T ⊆ X \ {a, b} → T.card = 3 →
      gInt10 B X (insert a T) + gInt10 B X (insert b T) ≡ 0 [ZMOD 5]) ∧
    (∀ U : Finset (Fin 32), U ⊆ X \ {a, b} → U.card = 2 →
      gInt10 B X (insert a (insert b U)) ≡ 0 [ZMOD 5]) := by
  have hXc : X.card = 10 := (mem_filter.mp hX).2.1
  have hPX : ({a, b} : Finset (Fin 32)) ⊆ X := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hPc : ({a, b} : Finset (Fin 32)).card = 2 := card_pair hab
  have h1 : ∀ T : Finset (Fin 32), T ⊆ X \ {a, b} → T.card = 3 →
      gInt10 B X (insert a T) + gInt10 B X (insert b T) ≡ 0 [ZMOD 5] := by
    intro T hT hTc
    have hTX : T ⊆ X := hT.trans sdiff_subset
    have haT : a ∉ T := fun h => (mem_sdiff.mp (hT h)).2 (mem_insert_self a {b})
    have hbT : b ∉ T := fun h => (mem_sdiff.mp (hT h)).2 (mem_insert_of_mem (mem_singleton_self b))
    have hharm := gInt10_harmonic hB hXc hTX hTc
    have hsplit : X \ T = {a, b} ∪ ((X \ {a, b}) \ T) := by
      ext x; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hxX, hxT⟩
        by_cases hxa : x = a
        · exact Or.inl (Or.inl hxa)
        · by_cases hxb : x = b
          · exact Or.inl (Or.inr hxb)
          · exact Or.inr ⟨⟨hxX, by simp [hxa, hxb]⟩, hxT⟩
      · rintro ((rfl | rfl) | ⟨⟨hxX, _⟩, hxT⟩)
        · exact ⟨haX, haT⟩
        · exact ⟨hbX, hbT⟩
        · exact ⟨hxX, hxT⟩
    have hdisj : Disjoint ({a, b} : Finset (Fin 32)) ((X \ {a, b}) \ T) := by
      rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_sdiff.mp hx2).1).2 hx1
    rw [hsplit, sum_union hdisj, sum_pair hab] at hharm
    have h5 : ((X \ {a, b}) \ T).card = 5 := by
      rw [card_sdiff_of_subset hT, card_sdiff_of_subset hPX, hXc, hPc, hTc]
    have hmod_sum : ∀ (S : Finset (Fin 32)) (f g : Fin 32 → ℤ) (m : ℤ),
        (∀ y ∈ S, f y ≡ g y [ZMOD m]) → (∑ y ∈ S, f y) ≡ (∑ y ∈ S, g y) [ZMOD m] := by
      intro S f g m
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp [Int.ModEq.refl]
      | @insert x s hx ih =>
        intro h
        rw [sum_insert hx, sum_insert hx]
        exact (h x (mem_insert_self x s)).add (ih fun y hy => h y (mem_insert_of_mem hy))
    have hrest : (∑ y ∈ (X \ {a, b}) \ T, gInt10 B X (insert y T)) ≡ 0 [ZMOD 5] := by
      have hterm : ∀ y ∈ (X \ {a, b}) \ T, gInt10 B X (insert y T) ≡ 1 [ZMOD 5] := by
        intro y hy
        have hy1 := (mem_sdiff.mp hy).1
        have hyT := (mem_sdiff.mp hy).2
        exact simple_pair_const_mod5 hB hX hPX hPc huniq (insert_subset hy1 hT)
          (by rw [card_insert_of_notMem hyT, hTc])
      have hsum := hmod_sum ((X \ {a, b}) \ T) (fun y => gInt10 B X (insert y T)) (fun _ => 1) 5 hterm
      rw [sum_const, h5] at hsum
      exact hsum.trans (by decide)
    -- gInt10(a∪T) + gInt10(b∪T) = -(∑ rest) ≡ 0 [ZMOD 5]
    have hneg : gInt10 B X (insert a T) + gInt10 B X (insert b T) =
        -(∑ y ∈ (X \ {a, b}) \ T, gInt10 B X (insert y T)) := by linarith
    rw [hneg]
    simpa using hrest.neg
  refine ⟨h1, ?_⟩
  intro U hU hUc
  have hUX : U ⊆ X := hU.trans sdiff_subset
  have haU : a ∉ U := fun h => (mem_sdiff.mp (hU h)).2 (mem_insert_self a {b})
  have hbU : b ∉ U := fun h => (mem_sdiff.mp (hU h)).2 (mem_insert_of_mem (mem_singleton_self b))
  have hharm_a := gInt10_harmonic hB hXc (insert_subset haX hUX) (by rw [card_insert_of_notMem haU, hUc])
  have hharm_b := gInt10_harmonic hB hXc (insert_subset hbX hUX) (by rw [card_insert_of_notMem hbU, hUc])
  have hsp_a : X \ insert a U = insert b ((X \ {a, b}) \ U) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxX, hx⟩
      by_cases hxb : x = b
      · exact Or.inl hxb
      · refine Or.inr ⟨⟨hxX, ?_⟩, fun hxU => hx (Or.inr hxU)⟩
        rintro (rfl | rfl)
        · exact hx (Or.inl rfl)
        · exact hxb rfl
    · rintro (rfl | ⟨⟨hxX, hne⟩, hxU⟩)
      · exact ⟨hbX, by simp [hab.symm, hbU]⟩
      · exact ⟨hxX, by rintro (rfl | h); exact hne (Or.inl rfl); exact hxU h⟩
  have hsp_b : X \ insert b U = insert a ((X \ {a, b}) \ U) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxX, hx⟩
      by_cases hxa : x = a
      · exact Or.inl hxa
      · refine Or.inr ⟨⟨hxX, ?_⟩, fun hxU => hx (Or.inr hxU)⟩
        rintro (rfl | rfl)
        · exact hxa rfl
        · exact hx (Or.inl rfl)
    · rintro (rfl | ⟨⟨hxX, hne⟩, hxU⟩)
      · exact ⟨haX, by simp [hab, haU]⟩
      · exact ⟨hxX, by rintro (rfl | h); exact hne (Or.inr rfl); exact hxU h⟩
  have hb_not : b ∉ (X \ {a, b}) \ U := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (by simp)
  have ha_not : a ∉ (X \ {a, b}) \ U := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (by simp)
  rw [hsp_a, sum_insert hb_not] at hharm_a
  rw [hsp_b, sum_insert ha_not] at hharm_b
  have hcomm_ab : insert b (insert a U) = insert a (insert b U) := insert_comm b a U
  rw [hcomm_ab] at hharm_a
  have hadd : 2 * gInt10 B X (insert a (insert b U)) +
      ∑ y ∈ (X \ {a, b}) \ U, (gInt10 B X (insert a (insert y U)) + gInt10 B X (insert b (insert y U))) = 0 := by
    have h1a : ∑ y ∈ (X \ {a, b}) \ U, gInt10 B X (insert y (insert a U)) =
        ∑ y ∈ (X \ {a, b}) \ U, gInt10 B X (insert a (insert y U)) :=
      sum_congr rfl fun y _ => by rw [insert_comm y a U]
    have h1b : ∑ y ∈ (X \ {a, b}) \ U, gInt10 B X (insert y (insert b U)) =
        ∑ y ∈ (X \ {a, b}) \ U, gInt10 B X (insert b (insert y U)) :=
      sum_congr rfl fun y _ => by rw [insert_comm y b U]
    rw [h1a] at hharm_a
    rw [h1b] at hharm_b
    rw [sum_add_distrib]
    linarith
  have hmod_sum2 : ∀ (S : Finset (Fin 32)) (f : Fin 32 → ℤ) (m : ℤ),
      (∀ y ∈ S, f y ≡ 0 [ZMOD m]) → (∑ y ∈ S, f y) ≡ 0 [ZMOD m] := by
    intro S f m
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp [Int.ModEq.refl]
    | @insert x s hx ih =>
      intro h
      rw [sum_insert hx]
      simpa using (h x (mem_insert_self x s)).add (ih fun y hy => h y (mem_insert_of_mem hy))
  have hsum_zero : (∑ y ∈ (X \ {a, b}) \ U,
      (gInt10 B X (insert a (insert y U)) + gInt10 B X (insert b (insert y U)))) ≡ 0 [ZMOD 5] := by
    refine hmod_sum2 ((X \ {a, b}) \ U) _ 5 fun y hy => ?_
    have hy1 := (mem_sdiff.mp hy).1
    have hyU := (mem_sdiff.mp hy).2
    exact h1 (insert y U) (insert_subset hy1 hU) (by rw [card_insert_of_notMem hyU, hUc])
  have h2z : 2 * gInt10 B X (insert a (insert b U)) ≡ 0 [ZMOD 5] := by
    have heq : 2 * gInt10 B X (insert a (insert b U)) =
        -(∑ y ∈ (X \ {a, b}) \ U,
          (gInt10 B X (insert a (insert y U)) + gInt10 B X (insert b (insert y U)))) := by linarith
    rw [heq]
    simpa using hsum_zero.neg
  change (2 * gInt10 B X (insert a (insert b U))) % 5 = 0 % 5 at h2z
  change (gInt10 B X (insert a (insert b U))) % 5 = 0 % 5
  omega

/-- **Simple-Pair Graph Obstruction**: every irregular 10-set `X` contains AT MOST 2 pairs `P ⊆ X`
whose deletion `X \ P` is uniquely covered (`covMult8 B (X \ P) = 1`).
Proof: no two disjoint simple pairs (`2K_2`), no triangle (`K_3`), and no 3-star (`K_{1,3}`)! -/
theorem simple_pairs_card_le_two {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B)
    {X : Finset (Fin 32)} (hX : X ∈ irreg10Sets B) :
    ((X.powersetCard 2).filter fun P => covMult8 B (X \ P) = 1).card ≤ 2 := by
  have hXc : X.card = 10 := (mem_filter.mp hX).2.1
  set E := (X.powersetCard 2).filter fun P => covMult8 B (X \ P) = 1
  -- Forbidden 1: No two disjoint pairs P, Q ∈ E
  have hno_disj : ∀ P ∈ E, ∀ Q ∈ E, ¬ Disjoint P Q := by
    intro P hP Q hQ hdisj
    obtain ⟨hPsub, hPu⟩ := mem_filter.mp hP
    obtain ⟨hPX, hPc⟩ := mem_powersetCard.mp hPsub
    obtain ⟨hQsub, hQu⟩ := mem_filter.mp hQ
    obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQsub
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hPc
    have haX : a ∈ X := hPX (by simp)
    have hbX : b ∈ X := hPX (by simp)
    have hrem_card : (X \ ({a, b} ∪ Q)).card = 6 := by
      rw [card_sdiff_of_subset (union_subset hPX hQX), card_union_of_disjoint hdisj, hXc,
          card_pair hab, hQc]
    obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq (s := X \ ({a, b} ∪ Q)) (n := 2) (by omega)
    have hU_ab : U ⊆ X \ {a, b} := fun x hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hUsub hx)).1, fun h => (mem_sdiff.mp (hUsub hx)).2 (mem_union_left Q h)⟩
    have hzero := (simple_pair_harmonic_conseq hB hX haX hbX hab hPu).2 U hU_ab hUc
    -- Yet insert a (insert b U) ⊆ X \ Q!
    have haU : a ∉ U := fun h => (mem_sdiff.mp (hU_ab h)).2 (by simp)
    have hbU : b ∉ U := fun h => (mem_sdiff.mp (hU_ab h)).2 (by simp)
    have hDsub : insert a (insert b U) ⊆ X \ Q := by
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hxU
      · exact mem_sdiff.mpr ⟨haX, disjoint_left.mp hdisj (by simp)⟩
      · exact mem_sdiff.mpr ⟨hbX, disjoint_left.mp hdisj (by simp)⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hUsub hxU)).1,
          fun hxQ => (mem_sdiff.mp (hUsub hxU)).2 (mem_union_right _ hxQ)⟩
    have hDc : (insert a (insert b U)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, haU]), card_insert_of_notMem hbU, hUc]
    have hone := simple_pair_const_mod5 hB hX hQX hQc hQu hDsub hDc
    have hbad := hzero.symm.trans hone
    exact absurd hbad (by decide)
  -- Forbidden 2: No triangle {a, b}, {b, c}, {a, c} ∈ E
  have hno_tri : ∀ a b c : Fin 32, a ≠ b → b ≠ c → a ≠ c →
      ({a, b} : Finset (Fin 32)) ∈ E → ({b, c} : Finset (Fin 32)) ∈ E →
      ({a, c} : Finset (Fin 32)) ∈ E → False := by
    intro a b c hab hbc hac h1 h2 h3
    have h1' := mem_filter.mp h1; have h1p := mem_powersetCard.mp h1'.1
    have h2' := mem_filter.mp h2; have h2p := mem_powersetCard.mp h2'.1
    have h3' := mem_filter.mp h3; have h3p := mem_powersetCard.mp h3'.1
    have haX : a ∈ X := h1p.1 (by simp)
    have hbX : b ∈ X := h1p.1 (by simp)
    have hcX : c ∈ X := h2p.1 (by simp)
    have habc_sub : ({a, b, c} : Finset (Fin 32)) ⊆ X := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have habc_c : ({a, b, c} : Finset (Fin 32)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    have hrem : (X \ {a, b, c}).card = 7 := by rw [card_sdiff_of_subset habc_sub, hXc, habc_c]
    obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (s := X \ {a, b, c}) (n := 3) (by omega)
    have haT : a ∉ T := fun h => (mem_sdiff.mp (hTsub h)).2 (by simp)
    have hbT : b ∉ T := fun h => (mem_sdiff.mp (hTsub h)).2 (by simp)
    have hT_ab : T ⊆ X \ {a, b} := fun x hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hTsub hx)).1, fun h => by
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> exact (mem_sdiff.mp (hTsub hx)).2 (by simp)⟩
    have hsum0 := (simple_pair_harmonic_conseq hB hX haX hbX hab h1'.2).1 T hT_ab hTc
    -- insert a T ⊆ X \ {b, c} => g ≡ 1; insert b T ⊆ X \ {a, c} => g ≡ 1!
    have hTa_sub : insert a T ⊆ X \ {b, c} := by
      intro x hx; simp only [mem_insert] at hx
      rcases hx with rfl | hxT
      · exact mem_sdiff.mpr ⟨haX, by simp [hab, hac]⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hTsub hxT)).1, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl <;> exact (mem_sdiff.mp (hTsub hxT)).2 (by simp)⟩
    have hTb_sub : insert b T ⊆ X \ {a, c} := by
      intro x hx; simp only [mem_insert] at hx
      rcases hx with rfl | hxT
      · exact mem_sdiff.mpr ⟨hbX, by simp [hab.symm, hbc]⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hTsub hxT)).1, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl <;> exact (mem_sdiff.mp (hTsub hxT)).2 (by simp)⟩
    have hga := simple_pair_const_mod5 hB hX h2p.1 h2p.2 h2'.2 hTa_sub (by rw [card_insert_of_notMem haT, hTc])
    have hgb := simple_pair_const_mod5 hB hX h3p.1 h3p.2 h3'.2 hTb_sub (by rw [card_insert_of_notMem hbT, hTc])
    have h2eq := (hga.add hgb).symm.trans hsum0
    exact absurd h2eq (by decide)
  -- Forbidden 3: No 3-star {a, b}, {a, c}, {a, d} ∈ E
  have hno_star : ∀ a b c d : Fin 32, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b} : Finset (Fin 32)) ∈ E → ({a, c} : Finset (Fin 32)) ∈ E →
      ({a, d} : Finset (Fin 32)) ∈ E → False := by
    intro a b c d hab hac had hbc hbd hcd h1 h2 h3
    have h1' := mem_filter.mp h1; have h1p := mem_powersetCard.mp h1'.1
    have h2' := mem_filter.mp h2; have h2p := mem_powersetCard.mp h2'.1
    have h3' := mem_filter.mp h3; have h3p := mem_powersetCard.mp h3'.1
    have haX : a ∈ X := h1p.1 (by simp)
    have hbX : b ∈ X := h1p.1 (by simp)
    have hcX : c ∈ X := h2p.1 (by simp)
    have hdX : d ∈ X := h3p.1 (by simp)
    have h4sub : ({a, b, c, d} : Finset (Fin 32)) ⊆ X := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4c : ({a, b, c, d} : Finset (Fin 32)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    have hrem : (X \ {a, b, c, d}).card = 6 := by rw [card_sdiff_of_subset h4sub, hXc, h4c]
    obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq (s := X \ {a, b, c, d}) (n := 2) (by omega)
    have hbU : b ∉ U := fun h => (mem_sdiff.mp (hUsub h)).2 (by simp)
    have hcU : c ∉ U := fun h => (mem_sdiff.mp (hUsub h)).2 (by simp)
    have hU_ac : U ⊆ X \ {a, c} := fun x hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hUsub hx)).1, fun h => by
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> exact (mem_sdiff.mp (hUsub hx)).2 (by simp)⟩
    have hT_ab : insert c U ⊆ X \ {a, b} := by
      intro x hx; simp only [mem_insert] at hx
      rcases hx with rfl | hxU
      · exact mem_sdiff.mpr ⟨hcX, by simp [hac.symm, hbc.symm]⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hUsub hxU)).1, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl <;> exact (mem_sdiff.mp (hUsub hxU)).2 (by simp)⟩
    have hsum0 := (simple_pair_harmonic_conseq hB hX haX hbX hab h1'.2).1
      (insert c U) hT_ab (by rw [card_insert_of_notMem hcU, hUc])
    have hac0 := (simple_pair_harmonic_conseq hB hX haX hcX hac h2'.2).2 U hU_ac hUc
    -- g_X(insert b (insert c U)) ≡ 0 [ZMOD 5], yet insert b (insert c U) ⊆ X \ {a, d} => ≡ 1!
    have hbc_sub : insert b (insert c U) ⊆ X \ {a, d} := by
      intro x hx; simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hxU
      · exact mem_sdiff.mpr ⟨hbX, by simp [hab.symm, hbd]⟩
      · exact mem_sdiff.mpr ⟨hcX, by simp [hac.symm, hcd]⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hUsub hxU)).1, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl <;> exact (mem_sdiff.mp (hUsub hxU)).2 (by simp)⟩
    have hbc1 := simple_pair_const_mod5 hB hX h3p.1 h3p.2 h3'.2 hbc_sub
      (by rw [card_insert_of_notMem (by simp [hbc, hbU]), card_insert_of_notMem hcU, hUc])
    have hbad : (0 + 1 : ℤ) ≡ 0 [ZMOD 5] := (hac0.add hbc1).symm.trans hsum0
    exact absurd hbad (by decide)
  -- Any graph with no 2K_2, no K_3, and no K_{1,3} has at most 2 edges!
  by_contra hgt
  have hge3 : 3 ≤ E.card := by omega
  obtain ⟨S, hSE, hSc⟩ := exists_subset_card_eq hge3
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hSc
  have he₁ : e₁ ∈ E := hSE (by rw [hSeq]; simp)
  have he₂ : e₂ ∈ E := hSE (by rw [hSeq]; simp)
  have he₃ : e₃ ∈ E := hSE (by rw [hSeq]; simp)
  have he₁c : e₁.card = 2 := (mem_powersetCard.mp (mem_filter.mp he₁).1).2
  have he₂c : e₂.card = 2 := (mem_powersetCard.mp (mem_filter.mp he₂).1).2
  have he₃c : e₃.card = 2 := (mem_powersetCard.mp (mem_filter.mp he₃).1).2
  -- e₁ and e₂ are not disjoint, so they share a vertex a
  obtain ⟨a, ha1, ha2⟩ := not_disjoint_iff.mp (hno_disj e₁ he₁ e₂ he₂)
  obtain ⟨b, hab, he₁_eq⟩ : ∃ b, a ≠ b ∧ e₁ = {a, b} := by
    obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp he₁c
    have ha : a ∈ ({u, v} : Finset (Fin 32)) := heq ▸ ha1
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha_eq | ha_eq
    · exact ⟨v, ha_eq ▸ huv, ha_eq ▸ heq⟩
    · exact ⟨u, (ha_eq ▸ huv).symm, (ha_eq ▸ heq).trans (pair_comm u a)⟩
  obtain ⟨c, hac, he₂_eq⟩ : ∃ c, a ≠ c ∧ e₂ = {a, c} := by
    obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp he₂c
    have ha : a ∈ ({u, v} : Finset (Fin 32)) := heq ▸ ha2
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha_eq | ha_eq
    · exact ⟨v, ha_eq ▸ huv, ha_eq ▸ heq⟩
    · exact ⟨u, (ha_eq ▸ huv).symm, (ha_eq ▸ heq).trans (pair_comm u a)⟩
  have hbc : b ≠ c := fun h => h12 (by rw [he₁_eq, he₂_eq, h])
  rw [he₁_eq] at he₁
  rw [he₂_eq] at he₂
  by_cases ha3 : a ∈ e₃
  · obtain ⟨d, had, he₃_eq⟩ : ∃ d, a ≠ d ∧ e₃ = {a, d} := by
      obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp he₃c
      have ha : a ∈ ({u, v} : Finset (Fin 32)) := heq ▸ ha3
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with ha_eq | ha_eq
      · exact ⟨v, ha_eq ▸ huv, ha_eq ▸ heq⟩
      · exact ⟨u, (ha_eq ▸ huv).symm, (ha_eq ▸ heq).trans (pair_comm u a)⟩
    have hbd : b ≠ d := fun h => h13 (by rw [he₁_eq, he₃_eq, h])
    have hcd : c ≠ d := fun h => h23 (by rw [he₂_eq, he₃_eq, h])
    rw [he₃_eq] at he₃
    exact hno_star a b c d hab hac had hbc hbd hcd he₁ he₂ he₃
  · -- e₃ does not contain a, yet intersects {a, b} and {a, c}, so b ∈ e₃ and c ∈ e₃ => e₃ = {b, c}!
    obtain ⟨x, hx1, hx3⟩ := not_disjoint_iff.mp (hno_disj {a, b} he₁ e₃ he₃)
    obtain ⟨y, hy2, hy3⟩ := not_disjoint_iff.mp (hno_disj {a, c} he₂ e₃ he₃)
    simp only [mem_insert, mem_singleton] at hx1 hy2
    have hb3 : b ∈ e₃ := by rcases hx1 with rfl | rfl; exact absurd hx3 ha3; exact hx3
    have hc3 : c ∈ e₃ := by rcases hy2 with rfl | rfl; exact absurd hy3 ha3; exact hy3
    have he₃_eq : e₃ = {b, c} := (eq_of_subset_of_card_le
      (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [card_pair hbc, he₃c])).symm
    rw [he₃_eq] at he₃
    exact hno_tri a b c hab hbc hac he₁ he₃ he₂

/-- If an 8-set `R` is covered by exactly two irregular 10-sets (`covMult8 B R = 2`), then at least
one of those two irregular 10-sets has NO simple pair. Otherwise, choosing a 4-subset
`D ⊆ R \ (P ∪ Q)` gives `g_X(D) + g_Y(D) ≡ 1 + 1 = 2 [ZMOD 5]`, contradicting `s15_16_32_mod5_congruence`. -/
private lemma s15_16_32_twice_covered_exists_no_simple {B : Finset (Finset (Fin 32))}
    (hB : IsSteiner 15 16 32 B) {R : Finset (Fin 32)} (hRc : R.card = 8)
    (hcov2 : covMult8 B R = 2) :
    ∃ X, X ∈ irreg10Sets B ∧ R ⊆ X ∧
      ¬ ((X.powersetCard 2).filter fun P => covMult8 B (X \ P) = 1).Nonempty := by
  obtain ⟨X, Y, hXY, hpair⟩ := card_eq_two.mp hcov2
  have hXmem : X ∈ (irreg10Sets B).filter (R ⊆ ·) := by rw [hpair]; simp
  have hYmem : Y ∈ (irreg10Sets B).filter (R ⊆ ·) := by rw [hpair]; simp
  obtain ⟨hX, hRX⟩ := mem_filter.mp hXmem
  obtain ⟨hY, hRY⟩ := mem_filter.mp hYmem
  have hXc : X.card = 10 := (mem_filter.mp hX).2.1
  have hYc : Y.card = 10 := (mem_filter.mp hY).2.1
  by_contra hnone
  push Not at hnone
  obtain ⟨P, hP⟩ := hnone X hX hRX
  obtain ⟨Q, hQ⟩ := hnone Y hY hRY
  obtain ⟨hPsub, hPu⟩ := mem_filter.mp hP
  obtain ⟨hPX, hPc⟩ := mem_powersetCard.mp hPsub
  obtain ⟨hQsub, hQu⟩ := mem_filter.mp hQ
  obtain ⟨hQY, hQc⟩ := mem_powersetCard.mp hQsub
  have hrem : 4 ≤ (R \ (P ∪ Q)).card := by
    have h1 := card_sdiff_add_card_inter R (P ∪ Q)
    have h2 : (R ∩ (P ∪ Q)).card ≤ (P ∪ Q).card := card_le_card inter_subset_right
    have h3 : (P ∪ Q).card ≤ P.card + Q.card := card_union_le P Q
    omega
  obtain ⟨D, hDsub, hDc⟩ := exists_subset_card_eq hrem
  have hDR : D ⊆ R := hDsub.trans sdiff_subset
  have hDXP : D ⊆ X \ P := fun z hz =>
    mem_sdiff.mpr ⟨hRX (hDR hz), fun hzP => (mem_sdiff.mp (hDsub hz)).2 (mem_union_left Q hzP)⟩
  have hDYQ : D ⊆ Y \ Q := fun z hz =>
    mem_sdiff.mpr ⟨hRY (hDR hz), fun hzQ => (mem_sdiff.mp (hDsub hz)).2 (mem_union_right P hzQ)⟩
  have hgX := simple_pair_const_mod5 hB hX hPX hPc hPu hDXP hDc
  have hgY := simple_pair_const_mod5 hB hY hQY hQc hQu hDYQ hDc
  have hcong := s15_16_32_mod5_congruence hB hRc hDR hDc
  have hsubXY : ({X, Y} : Finset (Finset (Fin 32))) ⊆
      univ.filter (fun Z : Finset (Fin 32) => R ⊆ Z ∧ Z.card = 10) := by
    intro Z hZ
    simp only [mem_insert, mem_singleton] at hZ
    rcases hZ with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hRX, hXc⟩
    · exact mem_filter.mpr ⟨mem_univ _, hRY, hYc⟩
  have hsum_eq : ∑ Z ∈ univ.filter (fun Z : Finset (Fin 32) => R ⊆ Z ∧ Z.card = 10),
      gInt10 B Z D = gInt10 B X D + gInt10 B Y D := by
    rw [← sum_pair (f := fun Z => gInt10 B Z D) hXY]
    symm
    refine sum_subset hsubXY fun Z hZ hZnot => ?_
    simp only [mem_filter, mem_univ, true_and] at hZ
    have hreg : ¬ IsIrregular 16 B Z := by
      intro hirr
      have hZmem : Z ∈ (irreg10Sets B).filter (R ⊆ ·) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ Z, hZ.2, hirr⟩, hZ.1⟩
      rw [hpair] at hZmem
      exact hZnot hZmem
    exact gInt10_eq_zero_of_regular hB hZ.2 hreg
  rw [hsum_eq] at hcong
  have hbad : (1 + 1 : ℤ) ≡ 1 [ZMOD 5] := (hgX.add hgY).symm.trans hcong
  exact absurd hbad (by decide)

/-- **HEADLINE UNCONDITIONAL BOUND ON `N_10` ALONE**:
In ANY Steiner system `S(15, 16, 32)` (with ZERO automorphism hypothesis), the number `N_10` of
irregular 10-subsets satisfies
`N_10 ≥ ⌈88 * C(32, 8) / 2025⌉ = 457,092`.
Proof: let `U_1` and `U_2` count 8-sets covered once and twice respectively, and let `A` count
irregular 10-sets having NO simple pair. Then `U_1 + 2 * A ≤ 2 * N_10` by
`simple_pairs_card_le_two`, and every `R ∈ U_2` must lie in some irregular 10-set with NO
simple pair (otherwise a 4-subset `D ⊆ R \ (P ∪ Q)` gives `1 + 1 ≡ 1 [ZMOD 5]`, contradiction),
yielding `U_2 ≤ 45 * A`. Combining with `2 * C ≤ 45 * N_10 + U_1` and
`3 * C ≤ 45 * N_10 + 2 * U_1 + U_2` eliminates `A, U_1, U_2` to give `88 * C ≤ 2025 * N_10`. -/
theorem s15_16_32_irregular_10sets_ge {B : Finset (Finset (Fin 32))} (hB : IsSteiner 15 16 32 B) :
    457092 ≤ (irreg10Sets B).card := by
  let Rall := (univ : Finset (Fin 32)).powersetCard 8
  let U1 := Rall.filter fun R => covMult8 B R = 1
  let U2 := Rall.filter fun R => covMult8 B R = 2
  let hasSimple : Finset (Fin 32) → Prop :=
    fun X => ((X.powersetCard 2).filter fun P => covMult8 B (X \ P) = 1).Nonempty
  let Aset := (irreg10Sets B).filter fun X => ¬ hasSimple X
  -- Double count incidences (R, X) with R ∈ Rall, X ∈ irreg10Sets B, R ⊆ X:
  have hinc : ∑ R ∈ Rall, covMult8 B R = 45 * (irreg10Sets B).card := by
    have h1 : ∑ R ∈ Rall, covMult8 B R =
        ∑ X ∈ irreg10Sets B, (Rall.filter (· ⊆ X)).card := by
      simp only [covMult8, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    have h2 : ∀ X ∈ irreg10Sets B, (Rall.filter (· ⊆ X)).card = 45 := by
      intro X hX
      have hXc : X.card = 10 := (mem_filter.mp hX).2.1
      have hfilt : Rall.filter (· ⊆ X) = X.powersetCard 8 := by
        ext R; simp only [Rall, mem_filter, mem_powersetCard, subset_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      rw [hfilt, card_powersetCard, hXc]
      norm_num [Nat.choose]
    rw [h1, sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  -- Lower bound 1: covMult8 B R + 1_{R ∈ U1} ≥ 2 for every R ∈ Rall!
  have hlow1 : 2 * Rall.card ≤ ∑ R ∈ Rall, covMult8 B R + U1.card := by
    have hsum_add : ∑ R ∈ Rall, covMult8 B R + U1.card =
        ∑ R ∈ Rall, (covMult8 B R + if covMult8 B R = 1 then 1 else 0) := by
      have hU1_sum : U1.card = ∑ R ∈ Rall, if covMult8 B R = 1 then 1 else 0 := by
        change (Rall.filter fun R => covMult8 B R = 1).card = _
        rw [card_eq_sum_ones, sum_filter]
      rw [sum_add_distrib, hU1_sum]
    rw [hsum_add]
    have hpt : ∀ R ∈ Rall, 2 ≤ covMult8 B R + if covMult8 B R = 1 then 1 else 0 := by
      intro R hR
      have hcov := s15_16_32_every_8set_covered hB (mem_powersetCard.mp hR).2
      by_cases h1 : covMult8 B R = 1
      · simp [h1]
      · simp [h1]; omega
    calc 2 * Rall.card = ∑ _R ∈ Rall, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ R ∈ Rall, (covMult8 B R + if covMult8 B R = 1 then 1 else 0) := sum_le_sum hpt
  -- Lower bound 2: covMult8 B R + 2 * 1_{R ∈ U1} + 1_{R ∈ U2} ≥ 3 for every R ∈ Rall!
  have hlow2 : 3 * Rall.card ≤ ∑ R ∈ Rall, covMult8 B R + 2 * U1.card + U2.card := by
    have hsum_add : ∑ R ∈ Rall, covMult8 B R + 2 * U1.card + U2.card =
        ∑ R ∈ Rall, (covMult8 B R + (if covMult8 B R = 1 then 2 else 0) +
          (if covMult8 B R = 2 then 1 else 0)) := by
      have hU1_sum : 2 * U1.card = ∑ R ∈ Rall, if covMult8 B R = 1 then 2 else 0 := by
        change 2 * (Rall.filter fun R => covMult8 B R = 1).card = _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      have hU2_sum : U2.card = ∑ R ∈ Rall, if covMult8 B R = 2 then 1 else 0 := by
        change (Rall.filter fun R => covMult8 B R = 2).card = _
        rw [card_eq_sum_ones, sum_filter]
      rw [sum_add_distrib, sum_add_distrib, hU1_sum, hU2_sum]
    rw [hsum_add]
    have hpt : ∀ R ∈ Rall, 3 ≤ covMult8 B R + (if covMult8 B R = 1 then 2 else 0) +
        (if covMult8 B R = 2 then 1 else 0) := by
      intro R hR
      have hcov := s15_16_32_every_8set_covered hB (mem_powersetCard.mp hR).2
      by_cases h1 : covMult8 B R = 1
      · simp [h1]
      · by_cases h2 : covMult8 B R = 2
        · simp [h2]
        · simp [h1, h2]; omega
    calc 3 * Rall.card = ∑ _R ∈ Rall, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ R ∈ Rall, (covMult8 B R + (if covMult8 B R = 1 then 2 else 0) +
          (if covMult8 B R = 2 then 1 else 0)) := sum_le_sum hpt
  -- Upper bound on U1: every R ∈ U1 lies in a unique X ∈ irreg10Sets B; X ∈ Aset contributes 0,
  -- and X ∉ Aset contributes ≤ 2 by `simple_pairs_card_le_two`, so `U1.card + 2 * Aset.card ≤ 2 * N`!
  have hU1_le : U1.card + 2 * Aset.card ≤ 2 * (irreg10Sets B).card := by
    have h1 : U1.card = ∑ R ∈ U1, ((irreg10Sets B).filter (R ⊆ ·)).card := by
      have hpt : ∀ R ∈ U1, ((irreg10Sets B).filter (R ⊆ ·)).card = 1 := fun R hR => (mem_filter.mp hR).2
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ R ∈ U1, ((irreg10Sets B).filter (R ⊆ ·)).card =
        ∑ X ∈ irreg10Sets B, (U1.filter (· ⊆ X)).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    have hA_sum : 2 * Aset.card = ∑ X ∈ irreg10Sets B, if ¬ hasSimple X then 2 else 0 := by
      change 2 * ((irreg10Sets B).filter fun X => ¬ hasSimple X).card = _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have h3 : ∀ X ∈ irreg10Sets B, (U1.filter (· ⊆ X)).card + (if ¬ hasSimple X then 2 else 0) ≤ 2 := by
      intro X hX
      have hXc : X.card = 10 := (mem_filter.mp hX).2.1
      have hcard_eq : (U1.filter (· ⊆ X)).card =
          ((X.powersetCard 2).filter fun P => covMult8 B (X \ P) = 1).card := by
        refine card_nbij (fun R => X \ R) (fun R hR => ?_) (fun R₁ hR₁ R₂ hR₂ heq => ?_)
          (fun P hP => ?_)
        · simp only [U1, Rall, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hR
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩)
          · rw [card_sdiff_of_subset hR.2, hXc, hR.1.1]
          · rw [Finset.sdiff_sdiff_eq_self hR.2]; exact hR.1.2
        · simp only [mem_coe, mem_filter] at hR₁ hR₂
          have heq' : X \ R₁ = X \ R₂ := heq
          rw [← Finset.sdiff_sdiff_eq_self hR₁.2, ← Finset.sdiff_sdiff_eq_self hR₂.2, heq']
        · simp only [mem_coe, mem_filter, mem_powersetCard] at hP
          refine ⟨X \ P, mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨subset_univ _, ?_⟩, hP.2⟩, sdiff_subset⟩), Finset.sdiff_sdiff_eq_self hP.1.1⟩
          rw [card_sdiff_of_subset hP.1.1, hXc, hP.1.2]
      rw [hcard_eq]
      by_cases hno : ¬ hasSimple X
      · simp only [hno, ↓reduceIte]
        have hempty : ((X.powersetCard 2).filter fun P => covMult8 B (X \ P) = 1) = ∅ :=
          not_nonempty_iff_eq_empty.mp hno
        rw [hempty, card_empty, zero_add]
        exact le_rfl
      · simp only [hno, ↓reduceIte, add_zero]
        exact simple_pairs_card_le_two hB hX
    calc U1.card + 2 * Aset.card
        = ∑ X ∈ irreg10Sets B, ((U1.filter (· ⊆ X)).card + if ¬ hasSimple X then 2 else 0) := by
            rw [h1, h2, hA_sum, ← sum_add_distrib]
      _ ≤ ∑ _X ∈ irreg10Sets B, 2 := sum_le_sum h3
      _ = 2 * (irreg10Sets B).card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Upper bound on U2: every R ∈ U2 lies in at least one X ∈ Aset, so `U2.card ≤ 45 * Aset.card`!
  have hU2_le : U2.card ≤ 45 * Aset.card := by
    have h1 : U2.card ≤ ∑ R ∈ U2, (Aset.filter (R ⊆ ·)).card := by
      calc U2.card = ∑ _R ∈ U2, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ R ∈ U2, (Aset.filter (R ⊆ ·)).card := sum_le_sum fun R hR => by
            have hR' : R ∈ Rall ∧ covMult8 B R = 2 := by simpa only [U2, mem_filter] using hR
            have hRc : R.card = 8 := by simpa only [Rall, mem_powersetCard, subset_univ, true_and] using hR'.1
            rcases s15_16_32_twice_covered_exists_no_simple hB hRc hR'.2 with ⟨X, hX, hRX, hno⟩
            have hXA : X ∈ Aset := by simpa only [Aset, mem_filter] using And.intro hX hno
            exact card_pos.mpr ⟨X, mem_filter.mpr ⟨hXA, hRX⟩⟩
    have h2 : ∑ R ∈ U2, (Aset.filter (R ⊆ ·)).card = ∑ Z ∈ Aset, (U2.filter (· ⊆ Z)).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    have h3 : ∀ Z ∈ Aset, (U2.filter (· ⊆ Z)).card ≤ 45 := by
      intro Z hZ
      have hZ' : Z ∈ irreg10Sets B ∧ ¬ hasSimple Z := by simpa only [Aset, mem_filter] using hZ
      have hZc : Z.card = 10 := (mem_filter.mp hZ'.1).2.1
      have hsub : U2.filter (· ⊆ Z) ⊆ Z.powersetCard 8 := by
        intro R hR
        have hR1 : R ∈ U2 ∧ R ⊆ Z := mem_filter.mp hR
        have hR2 : R ∈ Rall ∧ covMult8 B R = 2 := by simpa only [U2, mem_filter] using hR1.1
        have hRc : R.card = 8 := by simpa only [Rall, mem_powersetCard, subset_univ, true_and] using hR2.1
        exact mem_powersetCard.mpr ⟨hR1.2, hRc⟩
      have hle := card_le_card hsub
      rw [card_powersetCard, hZc] at hle
      have h45 : Nat.choose 10 8 = 45 := by decide
      omega
    calc U2.card ≤ ∑ Z ∈ Aset, (U2.filter (· ⊆ Z)).card := h2 ▸ h1
      _ ≤ ∑ _Z ∈ Aset, 45 := sum_le_sum h3
      _ = 45 * Aset.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hRall_card : Rall.card = 10518300 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    have h0 : Nat.choose 24 0 = 1 := Nat.choose_zero_right 24
    have h1 : Nat.choose 25 1 = 25 := by have h := Nat.add_one_mul_choose_eq 24 0; rw [h0] at h; change 25 * 1 = Nat.choose 25 1 * 1 at h; omega
    have h2 : Nat.choose 26 2 = 325 := by have h := Nat.add_one_mul_choose_eq 25 1; rw [h1] at h; change 26 * 25 = Nat.choose 26 2 * 2 at h; omega
    have h3 : Nat.choose 27 3 = 2925 := by have h := Nat.add_one_mul_choose_eq 26 2; rw [h2] at h; change 27 * 325 = Nat.choose 27 3 * 3 at h; omega
    have h4 : Nat.choose 28 4 = 20475 := by have h := Nat.add_one_mul_choose_eq 27 3; rw [h3] at h; change 28 * 2925 = Nat.choose 28 4 * 4 at h; omega
    have h5 : Nat.choose 29 5 = 118755 := by have h := Nat.add_one_mul_choose_eq 28 4; rw [h4] at h; change 29 * 20475 = Nat.choose 29 5 * 5 at h; omega
    have h6 : Nat.choose 30 6 = 593775 := by have h := Nat.add_one_mul_choose_eq 29 5; rw [h5] at h; change 30 * 118755 = Nat.choose 30 6 * 6 at h; omega
    have h7 : Nat.choose 31 7 = 2629575 := by have h := Nat.add_one_mul_choose_eq 30 6; rw [h6] at h; change 31 * 593775 = Nat.choose 31 7 * 7 at h; omega
    have h8 : Nat.choose 32 8 = 10518300 := by have h := Nat.add_one_mul_choose_eq 31 7; rw [h7] at h; change 32 * 2629575 = Nat.choose 32 8 * 8 at h; omega
    exact h8
  omega

end HarmonicBoundN10

end Erdos835

