import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Erdős Problem 835: Core Definitions and Design Replication Foundations

Defines `Property k` (mathematically identical to `FormalConjectures.ErdosProblems.835.Property`,
which uses the same namespace `Erdos835`),
Steiner systems `IsSteiner t k v B`, symmetry groups `AutSteiner`, `AutColoring`,
`ColorFixingSubgroup`, double-counting replication numbers, and the universal
nonexistence of proper subdesigns `S(k - 1, k, f)` for `k < f < 2 * k`.
-/

open Finset
open scoped Nat

namespace Erdos835

/-- The type of `k`-element subsets of `Fin n`. -/
abbrev KSub (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- Problem statement of Erdős Problem #835 (`Property k`), matching
`FormalConjectures.ErdosProblems.835.Property`:
the `k`-subsets of `Fin (2 * k)` can be `(k + 1)`-coloured so that every
`(k + 1)`-subset sees all `k + 1` colours. -/
def Property (k : ℕ) : Prop :=
  let K := {s : Finset (Fin (2 * k)) // s.card = k}
  ∃ c : K → Fin (k + 1),
    ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (image c {s : K | s.val ⊂ A}) = (univ : Finset (Fin (k + 1)))

/-- A `(k + 1)`-colouring `c` of `KSub (2 * k) k` is admissible if every
`(k + 1)`-subset contains `k`-subsets of all `k + 1` colours. -/
def IsAdmissible (k : ℕ) (c : KSub (2 * k) k → Fin (k + 1)) : Prop :=
  ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
    (image c {s : KSub (2 * k) k | s.val ⊂ A}) = (univ : Finset (Fin (k + 1)))

theorem property_iff_exists_admissible (k : ℕ) :
    Property k ↔ ∃ c, IsAdmissible k c := Iff.rfl

/-- A Steiner system `S(t, k, v)` on `Fin v` (intended parameter range `t ≤ k ≤ v`):
a family `B` of `k`-subsets such that every `t`-subset is contained in a unique block of `B`. -/
def IsSteiner (t k v : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  (∀ b ∈ B, b.card = k) ∧ ∀ T : Finset (Fin v), T.card = t → ∃! b, b ∈ B ∧ T ⊆ b

/-- Action of a permutation `g : Equiv.Perm (Fin n)` on a `k`-subset `s : KSub n k`. -/
def permActKSub {n k : ℕ} (g : Equiv.Perm (Fin n)) (s : KSub n k) : KSub n k :=
  ⟨s.val.map g.toEmbedding, by simp [s.2]⟩

@[simp]
lemma permActKSub_val {n k : ℕ} (g : Equiv.Perm (Fin n)) (s : KSub n k) :
    (permActKSub g s).val = s.val.map g.toEmbedding := rfl

@[simp]
lemma permActKSub_one {n k : ℕ} (s : KSub n k) :
    permActKSub (1 : Equiv.Perm (Fin n)) s = s := by
  ext x
  simp [permActKSub, Equiv.Perm.one_def]

lemma permActKSub_mul {n k : ℕ} (g h : Equiv.Perm (Fin n)) (s : KSub n k) :
    permActKSub (g * h) s = permActKSub g (permActKSub h s) := by
  ext x
  simp only [permActKSub, mem_map, Equiv.toEmbedding_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨h a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- Automorphism group of a block family `B` on `Fin v`. -/
def AutSteiner {v : ℕ} (B : Finset (Finset (Fin v))) : Subgroup (Equiv.Perm (Fin v)) where
  carrier := {g | ∀ b, b.map g.toEmbedding ∈ B ↔ b ∈ B}
  mul_mem' {g h} hg hh b := by
    have hmap : b.map (g * h).toEmbedding = (b.map h.toEmbedding).map g.toEmbedding := by
      ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨h a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [hmap, hg, hh]
  one_mem' b := by
    have : b.map (1 : Equiv.Perm (Fin v)).toEmbedding = b := by
      ext x; simp [Equiv.Perm.one_def]
    rw [this]
  inv_mem' {g} hg b := by
    have h1 := (hg (b.map g⁻¹.toEmbedding)).symm
    have h2 : (b.map g⁻¹.toEmbedding).map g.toEmbedding = b := by
      ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
      · intro hx; exact ⟨g⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
    rwa [h2] at h1

/-- Full symmetry group of an admissible colouring `c` (preserving the partition up to colour permutation). -/
def AutColoring (k : ℕ) (c : KSub (2 * k) k → Fin (k + 1)) : Subgroup (Equiv.Perm (Fin (2 * k))) where
  carrier := {g | ∃ σ : Equiv.Perm (Fin (k + 1)), ∀ s, c (permActKSub g s) = σ (c s)}
  mul_mem' {g h} := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, fun s => ?_⟩
    rw [permActKSub_mul, hσ, hτ]
    rfl
  one_mem' := ⟨1, fun s => by simp⟩
  inv_mem' {g} := by
    rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun s => ?_⟩
    have h := hσ (permActKSub g⁻¹ s)
    rw [← permActKSub_mul, mul_inv_cancel, permActKSub_one] at h
    exact Equiv.Perm.eq_inv_iff_eq.mpr h.symm

/-- The colour-fixing subgroup: permutations preserving every colour class individually. -/
def ColorFixingSubgroup (k : ℕ) (c : KSub (2 * k) k → Fin (k + 1)) :
    Subgroup (Equiv.Perm (Fin (2 * k))) where
  carrier := {g | ∀ s, c (permActKSub g s) = c s}
  mul_mem' {g h} hg hh s := by rw [permActKSub_mul, hg, hh]
  one_mem' s := by simp
  inv_mem' {g} hg s := by
    have h := hg (permActKSub g⁻¹ s)
    rw [← permActKSub_mul, mul_inv_cancel, permActKSub_one] at h
    exact h.symm

lemma colorFixing_le_autColoring (k : ℕ) (c : KSub (2 * k) k → Fin (k + 1)) :
    ColorFixingSubgroup k c ≤ AutColoring k c := fun _ hg => ⟨1, hg⟩

noncomputable instance instFintypeAutSteiner {n : ℕ} (B : Finset (Finset (Fin n))) :
    Fintype (AutSteiner B) := Fintype.ofFinite _

noncomputable instance instFintypeAutColoring (k : ℕ) (c : KSub (2 * k) k → Fin (k + 1)) :
    Fintype (AutColoring k c) := Fintype.ofFinite _

noncomputable instance instFintypeColorFixingSubgroup (k : ℕ) (c : KSub (2 * k) k → Fin (k + 1)) :
    Fintype (ColorFixingSubgroup k c) := Fintype.ofFinite _

/-- The `i`-th colour class of `c` as a family of `k`-subsets of `Fin (2 * k)`. -/
def colorClass (k : ℕ) (c : KSub (2 * k) k → Fin (k + 1)) (i : Fin (k + 1)) :
    Finset (Finset (Fin (2 * k))) :=
  (univ.filter fun s : KSub (2 * k) k => c s = i).image Subtype.val

lemma mem_colorClass_iff {k : ℕ} {c : KSub (2 * k) k → Fin (k + 1)} {i : Fin (k + 1)}
    {b : Finset (Fin (2 * k))} :
    b ∈ colorClass k c i ↔ ∃ hb : b.card = k, c ⟨b, hb⟩ = i := by
  simp only [colorClass, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, hs⟩, hcs, rfl⟩; exact ⟨hs, hcs⟩
  · rintro ⟨hb, hc⟩; exact ⟨⟨b, hb⟩, hc, rfl⟩

/-- The number of `k`-subsets strictly inside a `(k + 1)`-subset `A` is `k + 1`. -/
lemma card_ksub_ssubset {k : ℕ} {A : Finset (Fin (2 * k))} (hA : A.card = k + 1) :
    ({s : KSub (2 * k) k | s.val ⊂ A} : Finset _).card = k + 1 := by
  rw [← Nat.choose_succ_self_right k, ← hA, ← card_powersetCard]
  refine card_nbij Subtype.val (fun s hs => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun s hs => ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hs
    exact mem_coe.mpr (mem_powersetCard.mpr ⟨hs.subset, s.2⟩)
  · obtain ⟨hsA, hsc⟩ := mem_powersetCard.mp (mem_coe.mp hs)
    refine ⟨⟨s, hsc⟩, ?_, rfl⟩
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact hsA.ssubset_of_ne (by intro h; rw [h] at hsc; omega)

/-- Admissibility is equivalent to: distinct `k`-subsets sharing `k - 1` elements have distinct colours. -/
lemma isAdmissible_adj_ne {k : ℕ} {c : KSub (2 * k) k → Fin (k + 1)} (hc : IsAdmissible k c)
    {s t : KSub (2 * k) k} (hne : s ≠ t) (hinter : (s.val ∩ t.val).card = k - 1) :
    c s ≠ c t := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    apply hne
    ext x
    exact Fin.elim0 x
  have hU : (s.val ∪ t.val).card = k + 1 := by
    have := card_union_add_card_inter s.val t.val
    rw [s.2, t.2, hinter] at this
    omega
  have hcard := card_ksub_ssubset hU
  have himg := hc (s.val ∪ t.val) hU
  have hinj : Set.InjOn c ({u : KSub (2 * k) k | u.val ⊂ s.val ∪ t.val} : Finset _) := by
    rw [← card_image_iff, himg, card_univ, Fintype.card_fin, hcard]
  have hs_mem : s ∈ ({u : KSub (2 * k) k | u.val ⊂ s.val ∪ t.val} : Finset _) := by
    simp only [mem_filter, mem_univ, true_and]
    exact subset_union_left.ssubset_of_ne (by intro h; rw [← h, s.2] at hU; omega)
  have ht_mem : t ∈ ({u : KSub (2 * k) k | u.val ⊂ s.val ∪ t.val} : Finset _) := by
    simp only [mem_filter, mem_univ, true_and]
    exact subset_union_right.ssubset_of_ne (by intro h; rw [← h, t.2] at hU; omega)
  intro heq
  exact hne (hinj hs_mem ht_mem heq)

/-- If `c` is admissible with `k > 0`, then `c` is surjective on `Fin (k + 1)`. -/
lemma isAdmissible_surjective {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) : Function.Surjective c := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k)))) (n := k + 1)
    (by simp; omega)
  intro i
  have hi : i ∈ image c {s : KSub (2 * k) k | s.val ⊂ A} := by rw [hc A hA]; exact mem_univ i
  obtain ⟨s, -, hcs⟩ := mem_image.mp hi
  exact ⟨s, hcs⟩

/-- For an admissible colouring (`k > 0`), the induced colour permutation of `g ∈ AutColoring k c` is unique. -/
lemma autColoring_perm_unique {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) {g : Equiv.Perm (Fin (2 * k))}
    {σ τ : Equiv.Perm (Fin (k + 1))}
    (hσ : ∀ s, c (permActKSub g s) = σ (c s))
    (hτ : ∀ s, c (permActKSub g s) = τ (c s)) : σ = τ := by
  ext i
  obtain ⟨s, rfl⟩ := isAdmissible_surjective hk hc i
  rw [← hσ s, ← hτ s]

/-- The group homomorphism `AutColoring k c →* Equiv.Perm (Fin (k + 1))` sending each symmetry
to its unique induced colour permutation. -/
noncomputable def colorPermHom {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) : AutColoring k c →* Equiv.Perm (Fin (k + 1)) where
  toFun g := Classical.choose g.2
  map_one' := by
    apply autColoring_perm_unique hk hc (Classical.choose_spec (1 : AutColoring k c).2)
    intro s; simp
  map_mul' g h := by
    apply autColoring_perm_unique hk hc (Classical.choose_spec (g * h).2)
    intro s
    have hg := Classical.choose_spec g.2
    have hh := Classical.choose_spec h.2
    change c (permActKSub (g.1 * h.1) s) = (Classical.choose g.2) ((Classical.choose h.2) (c s))
    rw [permActKSub_mul, hg, hh]

lemma colorPermHom_spec {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) (g : AutColoring k c) (s : KSub (2 * k) k) :
    c (permActKSub g.1 s) = colorPermHom hk hc g (c s) :=
  Classical.choose_spec g.2 s

lemma mem_ker_colorPermHom_iff {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) (g : AutColoring k c) :
    g ∈ (colorPermHom hk hc).ker ↔ g.1 ∈ ColorFixingSubgroup k c := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h s
    have := colorPermHom_spec hk hc g s
    rw [h] at this
    simpa using this
  · intro h
    apply autColoring_perm_unique hk hc (colorPermHom_spec hk hc g)
    intro s; simpa using h s

/-- For any `(k - 1)`-subset `T` (`k > 0`), the `k + 1` extensions `T ∪ {x}` (`x ∉ T`)
receive all `k + 1` colours bijectively. -/
lemma extensions_bijective_colors {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) (T : Finset (Fin (2 * k))) (hT : T.card = k - 1) :
    ∀ i : Fin (k + 1), ∃! x : Fin (2 * k), ∃ hx : x ∉ T,
      c ⟨insert x T, by rw [card_insert_of_notMem hx, hT]; omega⟩ = i := by
  let extSet : Finset (Fin (2 * k)) := univ \ T
  have hextCard : extSet.card = k + 1 := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hT]
    omega
  let f : {x // x ∈ extSet} → Fin (k + 1) := fun x =>
    c ⟨insert x.1 T, by
      have hx : x.1 ∉ T := (mem_sdiff.mp x.2).2
      rw [card_insert_of_notMem hx, hT]; omega⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    by_contra hne
    have hxy_ne : x ≠ y := fun h => hne (Subtype.ext h)
    have hxT : x ∉ T := (mem_sdiff.mp hx).2
    have hyT : y ∉ T := (mem_sdiff.mp hy).2
    let sx : KSub (2 * k) k := ⟨insert x T, by rw [card_insert_of_notMem hxT, hT]; omega⟩
    let sy : KSub (2 * k) k := ⟨insert y T, by rw [card_insert_of_notMem hyT, hT]; omega⟩
    have hsne : sx ≠ sy := by
      intro h
      have hx_in : x ∈ sy.val := by rw [← h]; exact mem_insert_self x T
      rcases mem_insert.mp hx_in with rfl | hxT'
      · exact hxy_ne rfl
      · exact hxT hxT'
    have hinter : sx.val ∩ sy.val = T := by
      ext z
      simp only [sx, sy, mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hz, h2 | hz⟩
        · exact absurd h2 hxy_ne
        · exact hz
        · exact hz
        · exact hz
      · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩
    have hinter_card : (sx.val ∩ sy.val).card = k - 1 := by rw [hinter, hT]
    exact isAdmissible_adj_ne hc hsne hinter_card hxy
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [Fintype.card_coe, hextCard, Fintype.card_fin]
  intro i
  obtain ⟨⟨x, hx⟩, hfx⟩ := hf_bij.2 i
  have hxT : x ∉ T := (mem_sdiff.mp hx).2
  refine ⟨x, ⟨hxT, hfx⟩, ?_⟩
  rintro y ⟨hyT, hfy⟩
  have hy : y ∈ extSet := mem_sdiff.mpr ⟨mem_univ y, hyT⟩
  have : (⟨y, hy⟩ : {z // z ∈ extSet}) = ⟨x, hx⟩ := hf_inj (by exact hfy.trans hfx.symm)
  exact congrArg Subtype.val this

/-- Every colour class of an admissible `(k + 1)`-colouring (`k > 0`) is a Steiner system `S(k - 1, k, 2 * k)`. -/
theorem colorClass_isSteiner {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) (i : Fin (k + 1)) :
    IsSteiner (k - 1) k (2 * k) (colorClass k c i) := by
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨hcard, -⟩ := mem_colorClass_iff.mp hb
    exact hcard
  · intro T hT
    obtain ⟨x, ⟨hxT, hcx⟩, huniq⟩ := extensions_bijective_colors hk hc T hT i
    have hcard : (insert x T).card = k := by rw [card_insert_of_notMem hxT, hT]; omega
    refine ⟨insert x T, ⟨mem_colorClass_iff.mpr ⟨hcard, hcx⟩, subset_insert x T⟩, ?_⟩
    rintro b ⟨hb_mem, hTb⟩
    obtain ⟨hb_card, hcb⟩ := mem_colorClass_iff.mp hb_mem
    have hsdiff_card : (b \ T).card = 1 := by
      rw [card_sdiff_of_subset hTb, hb_card, hT]; omega
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hsdiff_card
    have hy_in : y ∈ b \ T := by rw [hy_eq]; exact mem_singleton_self y
    have hy_b : y ∈ b := (mem_sdiff.mp hy_in).1
    have hyT : y ∉ T := (mem_sdiff.mp hy_in).2
    have hb_eq : insert y T = b := by
      ext z
      simp only [mem_insert]
      constructor
      · rintro (rfl | hz)
        · exact hy_b
        · exact hTb hz
      · intro hz
        by_cases hzT : z ∈ T
        · exact Or.inr hzT
        · have : z ∈ b \ T := mem_sdiff.mpr ⟨hz, hzT⟩
          rw [hy_eq, mem_singleton] at this
          exact Or.inl this
    have hcy : c ⟨insert y T, by rw [card_insert_of_notMem hyT, hT]; omega⟩ = i := by
      have hsubeq : (⟨insert y T, by rw [card_insert_of_notMem hyT, hT]; omega⟩ : KSub (2 * k) k) =
          ⟨b, hb_card⟩ := Subtype.ext hb_eq
      rw [hsubeq]
      exact hcb
    have hyx : y = x := huniq y ⟨hyT, hcy⟩
    rw [← hb_eq, hyx]

/-- Double-counting replication identity for any Steiner system `S(k - 1, k, v)`:
for any subset `S` of size `j < k`, the number of blocks containing `S` satisfies
`#(blocks containing S) * (k - j) = C(v - j, k - 1 - j)`. -/
theorem steiner_card_containing {k v : ℕ} (hk : 0 < k) {B : Finset (Finset (Fin v))}
    (hB : IsSteiner (k - 1) k v B) (S : Finset (Fin v)) (hS : S.card < k) :
    (B.filter (S ⊆ ·)).card * (k - S.card) = (v - S.card).choose (k - 1 - S.card) := by
  -- Double count pairs (T, b) with S ⊆ T ⊆ b, |T| = k - 1, b ∈ B.
  let Tset : Finset (Finset (Fin v)) :=
    (univ \ S).powersetCard (k - 1 - S.card) |>.image (S ∪ ·)
  let Bset : Finset (Finset (Fin v)) := B.filter (S ⊆ ·)
  have hT_card : Tset.card = (v - S.card).choose (k - 1 - S.card) := by
    rw [card_image_of_injOn, card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    intro A hA C hC hAC
    dsimp only at hAC
    have hA' := (mem_powersetCard.mp hA).1
    have hC' := (mem_powersetCard.mp hC).1
    ext x
    constructor
    · intro hx
      have hxS : x ∉ S := (mem_sdiff.mp (hA' hx)).2
      have : x ∈ S ∪ C := by rw [← hAC]; exact mem_union_right S hx
      exact (mem_union.mp this).resolve_left hxS
    · intro hx
      have hxS : x ∉ S := (mem_sdiff.mp (hC' hx)).2
      have : x ∈ S ∪ A := by rw [hAC]; exact mem_union_right S hx
      exact (mem_union.mp this).resolve_left hxS
  have hT_mem : ∀ T, T ∈ Tset ↔ S ⊆ T ∧ T.card = k - 1 := by
    intro T
    simp only [Tset, mem_image, mem_powersetCard]
    constructor
    · rintro ⟨A, ⟨hAsub, hAcard⟩, rfl⟩
      have hdisj : Disjoint S A := disjoint_left.mpr fun x hxS hxA => (mem_sdiff.mp (hAsub hxA)).2 hxS
      refine ⟨subset_union_left, ?_⟩
      rw [card_union_of_disjoint hdisj, hAcard]
      omega
    · rintro ⟨hST, hTcard⟩
      refine ⟨T \ S, ⟨?_, ?_⟩, union_sdiff_of_subset hST⟩
      · intro x hx; exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
      · rw [card_sdiff_of_subset hST, hTcard]
  -- Count pairs (T, b) ∈ Tset ×ˢ Bset with T ⊆ b in two ways
  have h1 : ∑ T ∈ Tset, (Bset.filter (T ⊆ ·)).card = Tset.card := by
    have hsum : ∑ T ∈ Tset, (Bset.filter (T ⊆ ·)).card = Tset.card * 1 := by
      refine sum_const_nat fun T hT => ?_
      obtain ⟨hST, hTcard⟩ := (hT_mem T).mp hT
      obtain ⟨b, ⟨hbB, hTb⟩, huniq⟩ := hB.2 T hTcard
      have hEq : Bset.filter (T ⊆ ·) = {b} := by
        ext x
        simp only [Bset, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨hxB, -⟩, hTx⟩; exact huniq x ⟨hxB, hTx⟩
        · rintro rfl; exact ⟨⟨hbB, hST.trans hTb⟩, hTb⟩
      rw [hEq, card_singleton]
    omega
  have h2 : ∑ b ∈ Bset, (Tset.filter (· ⊆ b)).card = Bset.card * (k - S.card) := by
    refine sum_const_nat fun b hb => ?_
    have hbB : b ∈ B := (mem_filter.mp hb).1
    have hSb : S ⊆ b := (mem_filter.mp hb).2
    have hbc : b.card = k := hB.1 b hbB
    -- T ∈ Tset with T ⊆ b corresponds bijectively to choosing 1 element of b \ S to omit
    have hcard_eq : (b \ S).card = (Tset.filter (· ⊆ b)).card := by
      refine card_nbij (fun x => b.erase x) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        (fun T hT => ?_)
      · have hxb : x ∈ b := (mem_sdiff.mp (mem_coe.mp hx)).1
        have hxS : x ∉ S := (mem_sdiff.mp (mem_coe.mp hx)).2
        refine mem_coe.mpr (mem_filter.mpr ⟨(hT_mem (b.erase x)).mpr ⟨?_, ?_⟩, erase_subset x b⟩)
        · intro y hy
          exact mem_erase.mpr ⟨fun h => hxS (h ▸ hy), hSb hy⟩
        · rw [card_erase_of_mem hxb, hbc]
      · have hx₁b : x₁ ∈ b := (mem_sdiff.mp (mem_coe.mp hx₁)).1
        by_contra hne
        have : x₁ ∈ b.erase x₂ := mem_erase.mpr ⟨hne, hx₁b⟩
        have heq' : b.erase x₁ = b.erase x₂ := heq
        rw [← heq'] at this
        exact (mem_erase.mp this).1 rfl
      · simp only [mem_coe, mem_filter] at hT
        obtain ⟨hST, hTcard⟩ := (hT_mem T).mp hT.1
        have hsdiff : (b \ T).card = 1 := by rw [card_sdiff_of_subset hT.2, hbc, hTcard]; omega
        obtain ⟨x, hx_eq⟩ := card_eq_one.mp hsdiff
        have hxin : x ∈ b \ T := by rw [hx_eq]; exact mem_singleton_self x
        have hxb : x ∈ b := (mem_sdiff.mp hxin).1
        have hxT : x ∉ T := (mem_sdiff.mp hxin).2
        refine ⟨x, mem_coe.mpr (mem_sdiff.mpr ⟨hxb, fun hxS => hxT (hST hxS)⟩), ?_⟩
        ext y
        simp only [mem_erase]
        constructor
        · rintro ⟨hyx, hyb⟩
          by_contra hyT
          have : y ∈ b \ T := mem_sdiff.mpr ⟨hyb, hyT⟩
          rw [hx_eq, mem_singleton] at this
          exact hyx this
        · intro hyT
          exact ⟨fun h => hxT (h ▸ hyT), hT.2 hyT⟩
    rw [← hcard_eq, card_sdiff_of_subset hSb, hbc]
  have hswap : ∑ T ∈ Tset, (Bset.filter (T ⊆ ·)).card = ∑ b ∈ Bset, (Tset.filter (· ⊆ b)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  rw [← h2, ← hswap, h1, hT_card]

/-- Replication identity specialized to `S(k - 1, k, 2 * k)`:
`#(blocks containing S) * (k + 1) = C(2 * k - |S|, k - |S|)` for `|S| < k`. -/
theorem steiner_card_containing_double {k : ℕ} (hk : 0 < k) {B : Finset (Finset (Fin (2 * k)))}
    (hB : IsSteiner (k - 1) k (2 * k) B) (S : Finset (Fin (2 * k))) (hS : S.card < k) :
    (B.filter (S ⊆ ·)).card * (k + 1) = (2 * k - S.card).choose (k - S.card) := by
  have h1 := steiner_card_containing hk hB S hS
  have hcho : (k - S.card) * (2 * k - S.card).choose (k - S.card) =
      (k + 1) * (2 * k - S.card).choose (k - 1 - S.card) := by
    have hstep := Nat.choose_succ_right_eq (2 * k - S.card) (k - 1 - S.card)
    have hsub1 : k - 1 - S.card + 1 = k - S.card := by omega
    have hsub2 : 2 * k - S.card - (k - 1 - S.card) = k + 1 := by omega
    rw [hsub1, hsub2] at hstep
    linarith
  have hpos : 0 < k - S.card := by omega
  have hmul : ((B.filter (S ⊆ ·)).card * (k + 1)) * (k - S.card) =
      (2 * k - S.card).choose (k - S.card) * (k - S.card) := by
    calc ((B.filter (S ⊆ ·)).card * (k + 1)) * (k - S.card)
        = ((B.filter (S ⊆ ·)).card * (k - S.card)) * (k + 1) := by ring
      _ = (2 * k - S.card).choose (k - 1 - S.card) * (k + 1) := by rw [h1]
      _ = (k + 1) * (2 * k - S.card).choose (k - 1 - S.card) := by ring
      _ = (k - S.card) * (2 * k - S.card).choose (k - S.card) := hcho.symm
      _ = (2 * k - S.card).choose (k - S.card) * (k - S.card) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- No Steiner system `S(k - 1, k, f)` can exist for `k < f < 2 * k` (`k ≥ 2`).
Proof: pick any prime `q ∣ (f - k + 1)`; since `q ≤ k`, replication at `j = k - q` forces
`q ∣ C(f - k + q, q - 1)`, contradicting Lucas's theorem `C(f - k + q, q - 1) ≡ 1 (mod q)`. -/
theorem steiner_no_subdesign_between {k f : ℕ} (hk : 2 ≤ k) (hlo : k < f) (hhi : f < 2 * k) :
    ¬ ∃ B : Finset (Finset (Fin f)), IsSteiner (k - 1) k f B := by
  rintro ⟨B, hB⟩
  set m := f - k with hm_def
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < k := by omega
  set q := (m + 1).minFac with hq_def
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m + 1 := Nat.minFac_dvd (m + 1)
  have hq_le : q ≤ m + 1 := Nat.le_of_dvd (by omega) hq_dvd
  have hq_le_k : q ≤ k := by omega
  have hq_pos : 0 < q := hq_prime.pos
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  -- Choose a subset S of Fin f of size j = k - q < k
  obtain ⟨S, -, hS_card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin f))) (n := k - q)
    (by simp; omega)
  have hrep := steiner_card_containing (by omega) hB S (by omega)
  rw [hS_card] at hrep
  have hsub1 : k - (k - q) = q := by omega
  have hsub2 : f - (k - q) = m + q := by omega
  have hsub3 : k - 1 - (k - q) = q - 1 := by omega
  rw [hsub1, hsub2, hsub3] at hrep
  have hdvd : q ∣ (m + q).choose (q - 1) := ⟨(B.filter (S ⊆ ·)).card, by linarith⟩
  -- Apply Lucas's theorem mod q
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  obtain ⟨d, hd⟩ := hq_dvd
  have hmq : m + q = (q - 1) + q * d := by omega
  have hmod1 : (m + q) % q = q - 1 := by
    rw [hmq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (q - 1) % q = q - 1 := Nat.mod_eq_of_lt (by omega)
  have hdiv2 : (q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m + q) (k := q - 1) (p := q)
  rw [hmod1, hmod2, hdiv2, Nat.choose_self, Nat.choose_zero_right, mul_one] at hlucas
  have hzero : (m + q).choose (q - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
  change (m + q).choose (q - 1) % q = 1 % q at hlucas
  rw [hzero, Nat.mod_eq_of_lt (by omega)] at hlucas
  exact absurd hlucas (by decide)

/-- Two blocks of a Steiner system `S(k - 1, k, v)` sharing at least `k - 1` elements must be equal. -/
lemma steiner_eq_of_inter_card_ge {k v : ℕ} {B : Finset (Finset (Fin v))}
    (hB : IsSteiner (k - 1) k v B) {b₁ b₂ : Finset (Fin v)}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hinter : k - 1 ≤ (b₁ ∩ b₂).card) : b₁ = b₂ := by
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hinter
  have hTb₁ : T ⊆ b₁ := hTsub.trans inter_subset_left
  have hTb₂ : T ⊆ b₂ := hTsub.trans inter_subset_right
  obtain ⟨b, -, huniq⟩ := hB.2 T hTcard
  exact (huniq b₁ ⟨hb₁, hTb₁⟩).trans (huniq b₂ ⟨hb₂, hTb₂⟩).symm

/-- If `g ∈ AutColoring k c` induces colour permutation `σ`, then `g` maps `colorClass k c i`
to `colorClass k c (σ i)`; in particular if `σ i = i` then `g ∈ AutSteiner (colorClass k c i)`. -/
lemma colorClass_mem_autSteiner_of_fix {k : ℕ} (hk : 0 < k) {c : KSub (2 * k) k → Fin (k + 1)}
    (hc : IsAdmissible k c) (g : AutColoring k c) (i : Fin (k + 1))
    (hfix : colorPermHom hk hc g i = i) :
    g.1 ∈ AutSteiner (colorClass k c i) := by
  intro b
  simp only [mem_colorClass_iff]
  constructor
  · rintro ⟨hcard, hcb⟩
    have hbcard : b.card = k := by simpa using hcard
    refine ⟨hbcard, ?_⟩
    have hsp := colorPermHom_spec hk hc g ⟨b, hbcard⟩
    have hEq : permActKSub g.1 ⟨b, hbcard⟩ = ⟨b.map g.1.toEmbedding, hcard⟩ := Subtype.ext rfl
    rw [hEq, hcb] at hsp
    exact (colorPermHom hk hc g).injective (hsp.symm.trans hfix.symm)
  · rintro ⟨hbcard, hcb⟩
    have hcard : (b.map g.1.toEmbedding).card = k := by simpa using hbcard
    refine ⟨hcard, ?_⟩
    have hsp := colorPermHom_spec hk hc g ⟨b, hbcard⟩
    rw [hcb, hfix] at hsp
    exact hsp

end Erdos835

