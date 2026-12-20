import Erdos835.Automorphisms

/-!
# Erdős Problem 835: Automorphism Group Order Restrictions for `k = 16`

Proves unconditionally (pure-kernel Lean 4, no `sorry`, no `native_decide`):
1. **Single Steiner Prime Exclusions (`k16_autSteiner_prime_exclusions`)**:
   For ANY `S(15, 16, 32)`, none of `11, 13, 17` divides `|AutSteiner B|`.
2. **Large-Set Prime Candidate Set (`k16_autColoring_prime_dvd_mem`)**:
   For ANY admissible 17-colouring `c` of `J(32, 16)`, every prime dividing
   `|AutColoring 16 c|` lies in `{3, 5, 7, 17}`.
3. **Unique Cycle-Type Theorem (`k16_autColoring_unique_fix_card`)**:
   Every prime-order automorphism `g ∈ AutColoring 16 c` has UNIQUE fixed-point count:
   `q = 3 ↦ 2`, `q = 5 ↦ 2`, `q = 7 ↦ 4`, `q = 17 ↦ 15`.
4. **Squarefreeness (`k16_autColoring_no_sq_dvd`, `k16_autColoring_dvd_1785`)**:
   For every prime `q`, `q ^ 2 ∤ |AutColoring 16 c|`, hence `|AutColoring 16 c| ∣ 1785`.
5. **7-Element Order Candidate Set (`k16_autColoring_card_mem`, `k16_autColoring_card_le_21`)**:
   `|AutColoring 16 c| ∈ {1, 3, 5, 7, 15, 17, 21}` (hence `≤ 21`, down from `17! ≈ 3.56 × 10^14`;
   realizability of any candidate order remains open).
6. **Noncommutativity at Order 21 (`k16_autColoring_card21_nonabelian`)**:
   If `|AutColoring 16 c| = 21`, `AutColoring 16 c` is non-abelian (ruling out cyclic `C_21`).
7. **Global Fixed Point Theorem (`k16_autColoring_exists_global_fixed_point`)**:
   For EVERY admissible 17-colouring `c` of `J(32, 16)`, `AutColoring 16 c` fixes at least one
   point of `Fin 32` globally (`∃ x : Fin 32, ∀ g : AutColoring 16 c, g.1 x = x`).
-/

open Finset
open scoped Nat

namespace Erdos835

section K16PrimesAndCycleTypes

/-- For ANY `S(15, 16, 32)`, none of `11, 13, 17` divides `|AutSteiner B|`. -/
theorem k16_autSteiner_prime_exclusions {B : Finset (Finset (Fin 32))}
    (hB : IsSteiner 15 16 32 B) :
    ¬ (11 ∣ Fintype.card (AutSteiner B)) ∧
    ¬ (13 ∣ Fintype.card (AutSteiner B)) ∧
    ¬ (17 ∣ Fintype.card (AutSteiner B)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact autSteiner_universal_prime_gap (k := 16) (q := 11) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hB
  · exact autSteiner_universal_prime_gap (k := 16) (q := 13) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hB
  · exact autSteiner_no_order_succ (k := 16) (by decide) (by decide) hB

/-- Helper: faithful colour embedding specialized to `k = 16 = 2 ^ 4`. -/
lemma k16_colorPermHom_injective {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c) :
    Function.Injective (colorPermHom (by decide : 0 < 16) hc) :=
  colorPermHom_injective_of_pow_two (m := 4) (by decide) hc

/-- Every prime dividing `|AutColoring 16 c|` lies in `{3, 5, 7, 17}`. -/
theorem k16_autColoring_prime_dvd_mem {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    {q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ Fintype.card (AutColoring 16 c)) :
    q ∈ ({3, 5, 7, 17} : Finset ℕ) := by
  have hodd := autColoring_odd_order_of_four_dvd (k := 16) (by decide) (by decide) hc
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    obtain ⟨u, hu⟩ := hodd
    obtain ⟨w, hw⟩ := hdvd
    omega
  have hq_le17 : q ≤ 17 := by
    by_contra hgt
    exact autColoring_no_prime_gt_succ (k := 16) (by decide) hc hq (by omega) hdvd
  have hq_ne11 : q ≠ 11 := by
    intro h11
    subst h11
    exact autColoring_universal_prime_gap (k := 16) (q := 11) (by decide) (by decide)
      hq (by decide) (by decide) hc hdvd
  have hq_ne13 : q ≠ 13 := by
    intro h13
    subst h13
    exact autColoring_universal_prime_gap (k := 16) (q := 13) (by decide) (by decide)
      hq (by decide) (by decide) hc hdvd
  have hq_ge2 : 2 ≤ q := hq.two_le
  interval_cases q
  all_goals first
    | (exfalso; exact hq_ne2 rfl)
    | (exfalso; exact hq_ne11 rfl)
    | (exfalso; exact hq_ne13 rfl)
    | (exfalso; revert hq; decide)
    | decide

/-- **Unique Cycle-Type Theorem for `k = 16`**:
Every element `g ∈ AutColoring 16 c` of prime order `q` has `q ∈ {3, 5, 7, 17}` and a UNIQUE
fixed-point count: `2` for `q = 3`, `2` for `q = 5`, `4` for `q = 7`, `15` for `q = 17`. -/
theorem k16_autColoring_unique_fix_card {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    (g : AutColoring 16 c) {q : ℕ} (hq : Nat.Prime q) (hord : orderOf g.1 = q) :
    (q = 3 ∧ (fixFinset g.1).card = 2) ∨
    (q = 5 ∧ (fixFinset g.1).card = 2) ∨
    (q = 7 ∧ (fixFinset g.1).card = 4) ∨
    (q = 17 ∧ (fixFinset g.1).card = 15) := by
  have hg_ord : orderOf g = q := by rwa [← Subgroup.orderOf_coe]
  have hdvd : q ∣ Fintype.card (AutColoring 16 c) := by
    rw [← hg_ord]
    exact orderOf_dvd_card
  have hqmem := k16_autColoring_prime_dvd_mem hc hq hdvd
  have hdecomp := prime_order_cycle_decomp hq hord
  set c_cnt := (cycleOrbits g.1 q).card with hc_def
  set f := (fixFinset g.1).card with hf_def
  have hc_eq : (cycleOrbits g.1 q).card = c_cnt := hc_def.symm
  have hf_eq : (fixFinset g.1).card = f := hf_def.symm
  have hne1 : g.1 ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    exact hq.ne_one hord.symm
  have hc_pos : 1 ≤ c_cnt := by
    by_contra h0
    have hc0 : c_cnt = 0 := by omega
    have hfeq : f = 32 := by rw [hc0, zero_mul, zero_add] at hdecomp; exact hdecomp
    have hFuniv : fixFinset g.1 = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfeq)
    apply hne1
    exact Equiv.ext fun x => mem_fixFinset.mp (by rw [hFuniv]; exact mem_univ x)
  simp only [mem_insert, mem_singleton] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    by_contra hne
    have hcle9 : c_cnt ≤ 9 := by omega
    by_cases hle5 : c_cnt ≤ 5
    · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
        (a₁ := 0) (b₁ := 15) (by omega) (by omega) (by omega)
        (a₂ := 1) (b₂ := 12) (by omega) (by omega) (by omega)
      omega
    · interval_cases c_cnt
      · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
          (a₁ := 1) (b₁ := 12) (by omega) (by omega) (by omega)
          (a₂ := 2) (b₂ := 9) (by omega) (by omega) (by omega)
        omega
      · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
          (a₁ := 2) (b₁ := 9) (by omega) (by omega) (by omega)
          (a₂ := 3) (b₂ := 6) (by omega) (by omega) (by omega)
        omega
      · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
          (a₁ := 3) (b₁ := 6) (by omega) (by omega) (by omega)
          (a₂ := 4) (b₂ := 3) (by omega) (by omega) (by omega)
        omega
      · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
          (a₁ := 4) (b₁ := 3) (by omega) (by omega) (by omega)
          (a₂ := 5) (b₂ := 0) (by omega) (by omega) (by omega)
        omega
  · right; left; refine ⟨rfl, ?_⟩
    by_contra hne
    have hcle5 : c_cnt ≤ 5 := by omega
    by_cases hle3 : c_cnt ≤ 3
    · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
        (a₁ := 0) (b₁ := 15) (by omega) (by omega) (by omega)
        (a₂ := 1) (b₂ := 10) (by omega) (by omega) (by omega)
      omega
    · interval_cases c_cnt
      · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
          (a₁ := 1) (b₁ := 10) (by omega) (by omega) (by omega)
          (a₂ := 2) (b₂ := 5) (by omega) (by omega) (by omega)
        omega
      · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
          (a₁ := 2) (b₁ := 5) (by omega) (by omega) (by omega)
          (a₂ := 3) (b₂ := 0) (by omega) (by omega) (by omega)
        omega
  · right; right; left; refine ⟨rfl, ?_⟩
    by_contra hne
    have hcle3 : c_cnt ≤ 3 := by omega
    interval_cases c_cnt
    · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
        (a₁ := 0) (b₁ := 15) (by omega) (by omega) (by omega)
        (a₂ := 1) (b₂ := 8) (by omega) (by omega) (by omega)
      omega
    · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
        (a₁ := 0) (b₁ := 15) (by omega) (by omega) (by omega)
        (a₂ := 1) (b₂ := 8) (by omega) (by omega) (by omega)
      omega
    · have := conjugacy_unique_inv_decomp (k := 16) (by decide) hc g hq hord
        (a₁ := 1) (b₁ := 8) (by omega) (by omega) (by omega)
        (a₂ := 2) (b₂ := 1) (by omega) (by omega) (by omega)
      omega
  · right; right; right; refine ⟨rfl, ?_⟩
    omega

lemma k16_fix_card_of_order_3 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    {g : AutColoring 16 c} (hord : orderOf g.1 = 3) : (fixFinset g.1).card = 2 := by
  rcases k16_autColoring_unique_fix_card hc g (by decide) hord with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  all_goals omega

lemma k16_fix_card_of_order_5 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    {g : AutColoring 16 c} (hord : orderOf g.1 = 5) : (fixFinset g.1).card = 2 := by
  rcases k16_autColoring_unique_fix_card hc g (by decide) hord with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · omega
  · exact h
  all_goals omega

lemma k16_fix_card_of_order_7 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    {g : AutColoring 16 c} (hord : orderOf g.1 = 7) : (fixFinset g.1).card = 4 := by
  rcases k16_autColoring_unique_fix_card hc g (by decide) hord with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · omega
  · omega
  · exact h
  · omega

lemma k16_fix_card_of_order_17 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    {g : AutColoring 16 c} (hord : orderOf g.1 = 17) : (fixFinset g.1).card = 15 := by
  rcases k16_autColoring_unique_fix_card hc g (by decide) hord with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · omega
  · omega
  · omega
  · exact h

end K16PrimesAndCycleTypes

section Squarefreeness

/-- Elementary orbit-stabilizer counting for a finite subgroup `H ≤ Equiv.Perm (Fin n)` acting
on `Fin n`: for any `x : Fin n`, `|H · x| * |Stab_H(x)| = |H|`. -/
private lemma permSubgroup_orbit_mul_stab {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) [Fintype H]
    (x : Fin n) :
    (univ.image fun h : H => h.1 x).card * (univ.filter fun h : H => h.1 x = x).card =
      Fintype.card H := by
  let orb := univ.image fun h : H => h.1 x
  let stab := univ.filter fun h : H => h.1 x = x
  have hfib : ∀ y ∈ orb, (univ.filter fun h : H => h.1 x = y).card = stab.card := by
    intro y hy
    obtain ⟨g, -, rfl⟩ := mem_image.mp hy
    refine card_nbij (fun h : H => g⁻¹ * h) (fun h hh => ?_) (fun h₁ _ h₂ _ heq => ?_) (fun s hs => ?_)
    · simp only [mem_coe, mem_filter, mem_univ, true_and, stab] at hh ⊢
      have : (g⁻¹ * h).1 x = g.1⁻¹ (h.1 x) := rfl
      rw [this, hh]; exact g.1.symm_apply_apply x
    · exact mul_left_cancel heq
    · simp only [mem_coe, mem_filter, mem_univ, true_and, stab] at hs
      refine ⟨g * s, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), inv_mul_cancel_left g s⟩
      have : (g * s).1 x = g.1 (s.1 x) := rfl
      rw [this, hs]
  have hpart : Fintype.card H = ∑ y ∈ orb, (univ.filter fun h : H => h.1 x = y).card := by
    rw [← card_univ, ← card_biUnion]
    · congr 1; ext h
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff, orb, mem_image]
      exact ⟨h.1 x, ⟨h, rfl⟩, rfl⟩
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro h h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart, sum_congr rfl hfib, sum_const, smul_eq_mul]

/-- Uniform square-order exclusion for `q ∈ {3, 5, 7}`: if `H ≤ AutColoring 16 c` has card `q ^ 2`
and every order-`q` element of `AutColoring 16 c` has `≤ M` fixed points with `M < q` and
`M < 32 % q ^ 2`, then contradiction! -/
private lemma k16_no_prime_sq_of_fix_bound {c : KSub 32 16 → Fin 17}
    {q M : ℕ} (hq : Nat.Prime q) (hMq : M < q) (hMmod : M < 32 % (q ^ 2))
    (hfix : ∀ g : AutColoring 16 c, orderOf g.1 = q → (fixFinset g.1).card ≤ M) :
    ¬ (q ^ 2 ∣ Fintype.card (AutColoring 16 c)) := by
  intro hdvd
  have : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨H, hHcard_nat⟩ := Sylow.exists_subgroup_card_pow_prime (G := AutColoring 16 c) q (n := 2)
    (by rwa [Nat.card_eq_fintype_card])
  have : Fintype H := Fintype.ofFinite H
  have hHcard : Fintype.card H = q ^ 2 := by rwa [← Nat.card_eq_fintype_card]
  have hcomm : ∀ a b : H, a * b = b * a :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq hHcard_nat).is_comm.comm
  -- View H as a subgroup of Equiv.Perm (Fin 32)
  let Hperm : Subgroup (Equiv.Perm (Fin 32)) := H.map (AutColoring 16 c).subtype
  have : Fintype Hperm := Fintype.ofFinite Hperm
  have hHperm_eq : ∀ x : Fin 32,
      (univ.image fun h : H => h.1.1 x).card * (univ.filter fun h : H => h.1.1 x = x).card = q ^ 2 := by
    intro x
    have hp_mem : ∀ p : Hperm, p.1 ∈ AutColoring 16 c := fun p => by
      obtain ⟨g, _, hge⟩ := Subgroup.mem_map.mp p.2
      exact hge ▸ g.2
    let e : H ≃ Hperm :=
      { toFun := fun h => ⟨h.1.1, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩
        invFun := fun p => ⟨⟨p.1, hp_mem p⟩, by
            obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp p.2
            have hpeq : (⟨p.1, hp_mem p⟩ : AutColoring 16 c) = g := Subtype.ext hge.symm
            rw [hpeq]; exact hg⟩
        left_inv := fun h => Subtype.ext (Subtype.ext rfl)
        right_inv := fun p => Subtype.ext rfl }
    have hcard_orb : (univ.image fun h : H => h.1.1 x).card =
        (univ.image fun p : Hperm => p.1 x).card := by
      congr 1; ext y; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨h, hh⟩ => ⟨e h, hh⟩, fun ⟨p, hp⟩ => ⟨e.symm p, hp⟩⟩
    have hcard_stab : (univ.filter fun h : H => h.1.1 x = x).card =
        (univ.filter fun p : Hperm => p.1 x = x).card := by
      refine card_nbij (fun h : H => e h) (fun h hh => ?_) (fun h₁ _ h₂ _ heq => e.injective heq)
        (fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hh ⊢; exact hh
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢; exact hp
    have hcardH : Fintype.card Hperm = q ^ 2 := by
      rw [← Fintype.card_congr e, hHcard]
    rw [hcard_orb, hcard_stab, ← hcardH]
    exact permSubgroup_orbit_mul_stab Hperm x
  -- Every orbit of H on Fin 32 has size 1 or q ^ 2 (never q!)
  let orbH : Fin 32 → Finset (Fin 32) := fun x => univ.image fun h : H => h.1.1 x
  have horb_ne_q : ∀ x : Fin 32, (orbH x).card ≠ q := by
    intro x hxq
    have hstab_card : (univ.filter fun h : H => h.1.1 x = x).card = q := by
      have hm := hHperm_eq x
      rw [hxq] at hm
      have hpos : 0 < q := hq.pos
      have : q * (univ.filter fun h : H => h.1.1 x = x).card = q * q := by simpa [sq] using hm
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have h1_mem : (1 : H) ∈ univ.filter fun h : H => h.1.1 x = x := by
      simp [Equiv.Perm.one_def]
    have hex_ne1 : ∃ h : H, h.1.1 x = x ∧ h ≠ 1 := by
      by_contra hall
      push Not at hall
      have hsub : (univ.filter fun h : H => h.1.1 x = x) ⊆ {1} := by
        intro h hh; rw [mem_singleton]; exact hall h (mem_filter.mp hh).2
      have := card_le_card hsub
      rw [hstab_card, card_singleton] at this
      have := hq.two_le; omega
    obtain ⟨h, hfix_x, hne1⟩ := hex_ne1
    have hord_dvd : orderOf h ∣ q ^ 2 := by
      rw [← hHcard_nat]; exact orderOf_dvd_natCard h
    have hord_ne1 : orderOf h ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
    have hord_pos : 0 < orderOf h := orderOf_pos h
    have hq_dvd_ord : q ∣ orderOf h := by
      rcases (Nat.dvd_prime_pow hq).mp hord_dvd with ⟨j, hjle, hj⟩
      have hjpos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero] at hj
        exact hord_ne1 hj
      rw [hj]
      exact dvd_pow_self q (by omega)
    obtain ⟨r, hr⟩ := hq_dvd_ord
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr
      omega
    let h' : H := h ^ r
    have hh'_ord : orderOf h' = q := by
      rw [orderOf_pow, hr, Nat.gcd_eq_right (dvd_mul_left r q), Nat.mul_div_cancel _ hr_pos]
    have hh'_ord1 : orderOf h'.1.1 = q := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hh'_ord]
    have hh'_fix_x : h'.1.1 x = x := by
      have hpow_fix : ∀ m : ℕ, ((h ^ m : H).1.1) x = x := by
        intro m; induction m with
        | zero => simp [Equiv.Perm.one_def]
        | succ m ih =>
          have : ((h ^ (m + 1) : H).1.1) x = h.1.1 (((h ^ m : H).1.1) x) := by
            rw [pow_succ']; rfl
          rw [this, ih, hfix_x]
      exact hpow_fix r
    -- Since H is abelian, h' fixes EVERY point in orbH x!
    have horb_sub : orbH x ⊆ fixFinset h'.1.1 := by
      intro y hy
      obtain ⟨g, -, rfl⟩ := mem_image.mp hy
      rw [mem_fixFinset]
      have hcg : (h' * g).1.1 x = (g * h').1.1 x := by rw [hcomm h' g]
      have h1 : (h' * g).1.1 x = h'.1.1 (g.1.1 x) := rfl
      have h2 : (g * h').1.1 x = g.1.1 (h'.1.1 x) := rfl
      rw [← h1, hcg, h2, hh'_fix_x]
    have hle := card_le_card horb_sub
    have hleM := hfix h'.1 hh'_ord1
    rw [hxq] at hle
    omega
  -- Now partition Fin 32 into global fixed points F_H and orbits of size q ^ 2!
  let FH : Finset (Fin 32) := univ.filter fun x => ∀ h : H, h.1.1 x = x
  let mov := univ \ FH
  let orbs := mov.image orbH
  have horb_eq : ∀ x y, y ∈ orbH x → orbH y = orbH x := by
    intro x y hy
    obtain ⟨g, -, rfl⟩ := mem_image.mp hy
    ext z; simp only [orbH, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h * g, rfl⟩
    · rintro ⟨h, rfl⟩
      refine ⟨h * g⁻¹, ?_⟩
      change (h * g⁻¹ * g).1.1 x = h.1.1 x
      rw [mul_assoc, inv_mul_cancel, mul_one]
  have horb_size_sq : ∀ x ∈ mov, (orbH x).card = q ^ 2 := by
    intro x hx
    have hnotF : ¬ ∀ h : H, h.1.1 x = x := by
      intro hall; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ x, hall⟩)
    have hne1 : (orbH x).card ≠ 1 := by
      intro h1
      apply hnotF; intro h
      have hxmem : x ∈ orbH x := mem_image.mpr ⟨1, mem_univ _, by simp [Equiv.Perm.one_def]⟩
      have hhxmem : h.1.1 x ∈ orbH x := mem_image.mpr ⟨h, mem_univ _, rfl⟩
      obtain ⟨y, hy⟩ := card_eq_one.mp h1
      rw [hy, mem_singleton] at hxmem hhxmem
      rw [hhxmem, hxmem]
    have hdvd_orb : (orbH x).card ∣ q ^ 2 := ⟨_, (hHperm_eq x).symm⟩
    rcases (Nat.dvd_prime_pow hq).mp hdvd_orb with ⟨j, hjle, hj⟩
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · simp at hj; exact absurd hj hne1
    · simp at hj; exact absurd hj (horb_ne_q x)
    · exact hj
  have horbs_disj : (orbs : Set (Finset (Fin 32))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [orbs, mem_coe, mem_image] at hO₁ hO₂
    obtain ⟨x₁, _, rfl⟩ := hO₁
    obtain ⟨x₂, _, rfl⟩ := hO₂
    rw [Function.onFun, id, disjoint_left]
    intro z hz1 hz2
    exact hne ((horb_eq x₁ z hz1).symm.trans (horb_eq x₂ z hz2))
  have hbiUnion : orbs.biUnion id = mov := by
    ext y
    simp only [mem_biUnion, orbs, mem_image, id]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      refine mem_sdiff.mpr ⟨mem_univ y, fun hyF => ?_⟩
      have hcard1 : (orbH y).card = 1 := by
        have heq : orbH y = {y} := by
          ext z; simp only [orbH, mem_image, mem_univ, true_and, mem_singleton]
          exact ⟨fun ⟨h, hh⟩ => hh ▸ (mem_filter.mp hyF).2 h,
                 fun hz => ⟨1, by simp [Equiv.Perm.one_def, hz]⟩⟩
        rw [heq, card_singleton]
      rw [horb_eq x y hy, horb_size_sq x hx] at hcard1
      have := hq.two_le; nlinarith
    · intro hy
      exact ⟨orbH y, ⟨y, hy, rfl⟩, mem_image.mpr ⟨1, mem_univ _, by simp [Equiv.Perm.one_def]⟩⟩
  have hmov_dvd : q ^ 2 ∣ mov.card := by
    rw [← hbiUnion, card_biUnion horbs_disj]
    have hpt : ∀ O ∈ orbs, O.card = q ^ 2 := by
      intro O hO
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
      exact horb_size_sq x hx
    simp only [id]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
    exact dvd_mul_left (q ^ 2) orbs.card
  have h32 : FH.card + mov.card = 32 := by
    have hunion : FH ∪ mov = univ := union_sdiff_of_subset (subset_univ FH)
    have hdisj : Disjoint FH mov := disjoint_sdiff
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  obtain ⟨t, ht⟩ := hmov_dvd
  have hFH_ge : 32 % (q ^ 2) ≤ FH.card := by
    have hmod : FH.card % (q ^ 2) = 32 % (q ^ 2) := by
      conv_rhs => rw [← h32]
      rw [ht, Nat.add_mul_mod_self_left]
    rw [← hmod]
    exact Nat.mod_le FH.card (q ^ 2)
  -- Pick any element h ∈ H of order q; FH ⊆ fixFinset h.1.1 gives 32 % q^2 ≤ M, contradiction!
  have hq_dvd_H : q ∣ Nat.card H := by rw [hHcard_nat]; exact dvd_pow_self q (by decide)
  obtain ⟨h, hh_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) q hq_dvd_H
  have hh1_ord : orderOf h.1.1 = q := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hh_ord]
  have hFH_sub : FH ⊆ fixFinset h.1.1 := by
    intro x hx
    exact mem_fixFinset.mpr ((mem_filter.mp hx).2 h)
  have hle1 := card_le_card hFH_sub
  have hleM := hfix h.1 hh1_ord
  omega

/-- **Squarefreeness Theorem for `k = 16`**:
For EVERY prime `q`, `q ^ 2` does NOT divide `|AutColoring 16 c|`. -/
theorem k16_autColoring_no_sq_dvd {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    {q : ℕ} (hq : Nat.Prime q) :
    ¬ (q ^ 2 ∣ Fintype.card (AutColoring 16 c)) := by
  intro hdvd
  have hq_dvd : q ∣ Fintype.card (AutColoring 16 c) := dvd_trans (dvd_pow_self q (by decide)) hdvd
  have hqmem := k16_autColoring_prime_dvd_mem hc hq hq_dvd
  simp only [mem_insert, mem_singleton] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · exact k16_no_prime_sq_of_fix_bound (q := 3) (M := 2) (by decide) (by decide) (by decide)
      (fun g hg => le_of_eq (k16_fix_card_of_order_3 hc hg)) hdvd
  · exact k16_no_prime_sq_of_fix_bound (q := 5) (M := 2) (by decide) (by decide) (by decide)
      (fun g hg => le_of_eq (k16_fix_card_of_order_5 hc hg)) hdvd
  · exact k16_no_prime_sq_of_fix_bound (q := 7) (M := 4) (by decide) (by decide) (by decide)
      (fun g hg => le_of_eq (k16_fix_card_of_order_7 hc hg)) hdvd
  · -- q = 17: AutColoring 16 c embeds into Equiv.Perm (Fin 17) of order 17!, and 17^2 ∤ 17!
    have hinj := k16_colorPermHom_injective hc
    let rng := (colorPermHom (by decide : 0 < 16) hc).range
    have : Fintype rng := Fintype.ofFinite rng
    have hcard_eq : Fintype.card (AutColoring 16 c) = Fintype.card rng := by
      refine Fintype.card_congr (Equiv.ofBijective
        (fun g => ⟨colorPermHom (by decide : 0 < 16) hc g, ⟨g, rfl⟩⟩) ⟨?_, ?_⟩)
      · intro g₁ g₂ h; exact hinj (congr_arg Subtype.val h)
      · rintro ⟨_, g, rfl⟩; exact ⟨g, rfl⟩
    have hdvd_fact : Fintype.card (AutColoring 16 c) ∣ 17! := by
      rw [hcard_eq, ← Nat.card_eq_fintype_card]
      have h1 := Subgroup.card_subgroup_dvd_card rng
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin (16 + 1))), Fintype.card_perm, Fintype.card_fin] at h1
      exact h1
    have h17sq : 17 ^ 2 ∣ 17! := dvd_trans hdvd hdvd_fact
    have hnot : ¬ (17 ^ 2 ∣ 17!) := by
      rw [Nat.factorial_succ, sq]
      intro h
      have h17_16 : 17 ∣ 16! := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 17)).mp h
      have := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 17)).mp h17_16
      omega
    exact hnot h17sq

/-- Consequently, `|AutColoring 16 c|` divides `3 * 5 * 7 * 17 = 1785`. -/
theorem k16_autColoring_dvd_1785 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c) :
    Fintype.card (AutColoring 16 c) ∣ 1785 := by
  set N := Fintype.card (AutColoring 16 c)
  have hNpos : 0 < N := Fintype.card_pos
  have h1785 : (1785 : ℕ) = 3 * 5 * 7 * 17 := by decide
  rw [h1785]
  rw [← Nat.factorization_le_iff_dvd (by omega) (by decide)]
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hdvd : p ∣ N
    · have hle1 : N.factorization p ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ N.factorization p := by omega
        have hsq : p ^ 2 ∣ N :=
          dvd_trans (Nat.pow_dvd_pow p hge2) (Nat.ordProj_dvd N p)
        exact k16_autColoring_no_sq_dvd hc hp hsq
      have hpmem := k16_autColoring_prime_dvd_mem hc hp hdvd
      have h1_le : 1 ≤ (3 * 5 * 7 * 17 : ℕ).factorization p := by
        simp only [mem_insert, mem_singleton] at hpmem
        rcases hpmem with rfl | rfl | rfl | rfl
        · exact (Nat.Prime.dvd_iff_one_le_factorization hp (by decide)).mp (by decide)
        · exact (Nat.Prime.dvd_iff_one_le_factorization hp (by decide)).mp (by decide)
        · exact (Nat.Prime.dvd_iff_one_le_factorization hp (by decide)).mp (by decide)
        · exact (Nat.Prime.dvd_iff_one_le_factorization hp (by decide)).mp (by decide)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime N hp]
    exact Nat.zero_le _

end Squarefreeness

section SylowNormalizerAndClassification

/-- Helper: if `h` normalizes a cyclic prime-order subgroup `P = ⟨g⟩`, then `h` preserves `fixFinset g`. -/
private lemma normalizer_preserves_fixFinset {n q : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {P : Subgroup G} {g : G} (hgP : g ∈ P) (hPcard : Nat.card P = q) (_ : Nat.Prime q)
    (hord : orderOf g = q) {h : G} (hh : h ∈ Subgroup.normalizer (P : Set G)) :
    ∀ x ∈ fixFinset g.1, h.1 x ∈ fixFinset g.1 := by
  intro x hx
  rw [mem_fixFinset] at hx ⊢
  -- h⁻¹ * g * h ∈ P, and every element of P is a power of g!
  have hconj_mem : h⁻¹ * g * h ∈ P := by
    have := (Subgroup.mem_normalizer_iff.mp hh) g
    have h1 : h * g * h⁻¹ ∈ P := this.mp hgP
    -- Use h⁻¹ ∈ normalizer P as well!
    have hinv : h⁻¹ ∈ Subgroup.normalizer (P : Set G) := Subgroup.inv_mem _ hh
    simpa [inv_inv] using (Subgroup.mem_normalizer_iff.mp hinv g).mp hgP
  have hzpow_eq : Subgroup.zpowers g = P := by
    have hle : Subgroup.zpowers g ≤ P := Subgroup.zpowers_le.mpr hgP
    have hcard1 : Nat.card (Subgroup.zpowers g) = q := by rw [Nat.card_zpowers, hord]
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hPcard, hcard1])
  rw [← hzpow_eq] at hconj_mem
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
  have hgm_fix : (g ^ m).1 x = x := by
    have hnat : ∀ k : ℕ, (g ^ k).1 x = x := by
      intro k; induction k with
      | zero => simp [Equiv.Perm.one_def]
      | succ k ih =>
        have : (g ^ (k + 1)).1 x = g.1 ((g ^ k).1 x) := by rw [pow_succ']; rfl
        rw [this, ih, hx]
    cases m with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      have h1 : (g ^ (k + 1)).1 x = x := hnat (k + 1)
      have h2 : (g ^ Int.negSucc k) = (g ^ (k + 1))⁻¹ := zpow_negSucc g k
      rw [h2]
      have h3 : ((g ^ (k + 1))⁻¹).1 ((g ^ (k + 1)).1 x) = x := by
        change ((g ^ (k + 1))⁻¹ * (g ^ (k + 1))).1 x = x
        rw [inv_mul_cancel]; rfl
      rwa [h1] at h3
  have hmul : (h⁻¹ * g * h).1 x = x := by rw [← hm, hgm_fix]
  have hstep : h.1 ((h⁻¹ * g * h).1 x) = g.1 (h.1 x) := by
    change (h * (h⁻¹ * g * h)).1 x = (g * h).1 x
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← hstep, hmul]

/-- Helper: if `h : Equiv.Perm (Fin n)` of prime order `q` preserves a finset `S` with `¬ (q ∣ S.card)`,
then `h` fixes at least one point of `S`; and if `S.card < q`, then `h` fixes EVERY point of `S`! -/
private lemma prime_order_perm_fix_in_invariant {n q : ℕ} {h : Equiv.Perm (Fin n)}
    (hq : Nat.Prime q) (hord : orderOf h = q) {S : Finset (Fin n)}
    (hS : ∀ x ∈ S, h x ∈ S) :
    (¬ (q ∣ S.card) → ∃ x ∈ S, h x = x) ∧
    (S.card < q → ∀ x ∈ S, h x = x) := by
  have hhq : h ^ q = 1 := by rw [← hord]; exact pow_orderOf_eq_one h
  have hS_pow : ∀ k : ℕ, ∀ x ∈ S, (h ^ k) x ∈ S := by
    intro k; induction k with
    | zero => intro x hx; simpa [Equiv.Perm.one_def] using hx
    | succ k ih =>
      intro x hx
      have : (h ^ (k + 1)) x = h ((h ^ k) x) := by rw [pow_succ']; rfl
      rw [this]; exact hS _ (ih x hx)
  have horb_sub : ∀ x ∈ S, orbitSet h q x ⊆ S := by
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    exact hS_pow i x hx
  -- Every moving point x ∈ S has orbitSet h q x ⊆ S of size q!
  let Sfix := S.filter fun x => h x = x
  let Smov := S.filter fun x => h x ≠ x
  let orbs := Smov.image (orbitSet h q)
  have hdisj : (orbs : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [orbs, mem_coe, mem_image] at hO₁ hO₂
    obtain ⟨x₁, _, rfl⟩ := hO₁
    obtain ⟨x₂, _, rfl⟩ := hO₂
    rw [Function.onFun, id, disjoint_left]
    intro y hy1 hy2
    exact hne ((orbitSet_eq_of_mem hord hq.pos hy1).symm.trans (orbitSet_eq_of_mem hord hq.pos hy2))
  have hbi : orbs.biUnion id = Smov := by
    ext y
    simp only [mem_biUnion, orbs, mem_image, id]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      refine mem_filter.mpr ⟨horb_sub x (mem_filter.mp hx).1 hy, fun hyfix => ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      have : h x = x := by
        have h1 : (h ^ i) (h x) = (h ^ i) x := by
          have hc : h * h ^ i = h ^ i * h := Commute.self_pow h i
          have h2 : (h * h ^ i) x = (h ^ i * h) x := by rw [hc]
          simpa [Equiv.Perm.mul_apply, hyfix] using h2.symm
        exact (h ^ i).injective h1
      exact (mem_filter.mp hx).2 this
    · intro hy
      exact ⟨orbitSet h q y, ⟨y, hy, rfl⟩,
        mem_image.mpr ⟨0, mem_range.mpr hq.pos, by simp [Equiv.Perm.one_def]⟩⟩
  have hmov_dvd : q ∣ Smov.card := by
    rw [← hbi, card_biUnion hdisj]
    have hpt : ∀ O ∈ orbs, O.card = q := by
      intro O hO
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
      exact orbitSet_card_eq hq hord (mem_filter.mp hx).2
    simp only [id]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
    exact dvd_mul_left q orbs.card
  have hSsplit : S.card = Sfix.card + Smov.card := by
    have hunion : S = Sfix ∪ Smov := by ext x; simp only [Sfix, Smov, mem_union, mem_filter]; tauto
    have hdj : Disjoint Sfix Smov := by
      rw [disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hunion, card_union_of_disjoint hdj]
  constructor
  · intro hndvd
    have hpos : 0 < Sfix.card := by
      by_contra h0
      have : Sfix.card = 0 := by omega
      rw [this, zero_add] at hSsplit
      exact hndvd (hSsplit ▸ hmov_dvd)
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  · intro hlt x hx
    by_contra hmove
    have hle : q ≤ S.card := by
      have h1 := orbitSet_card_eq hq hord hmove
      rw [← h1]; exact card_le_card (horb_sub x hx)
    omega

/-- **Normalizer Lemma 1**: If `P_7 : Sylow 7 (AutColoring 16 c)` has card `7`, then
`5 ∤ Nat.card (Subgroup.normalizer (P_7 : Set (AutColoring 16 c)))`. -/
private lemma k16_five_ndvd_normalizer_sylow7 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    (h7dvd : 7 ∣ Fintype.card (AutColoring 16 c))
    (P7 : Sylow 7 (AutColoring 16 c)) :
    ¬ (5 ∣ Nat.card (Subgroup.normalizer (P7 : Set (AutColoring 16 c)))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP7_card : Nat.card P7 = 7 := by
    have hd1 : 7 ∣ Nat.card P7 := P7.dvd_card_of_dvd_card (by rwa [Nat.card_eq_fintype_card])
    have hsq : ¬ (7 ^ 2 ∣ Nat.card P7) := fun h =>
      k16_autColoring_no_sq_dvd hc (by decide)
        (dvd_trans h (by rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card P7.toSubgroup))
    obtain ⟨j, hj⟩ := P7.2.exists_card_eq
    rw [hj] at hd1 hsq ⊢
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero] at hd1
      omega
    have hj_lt2 : j < 2 := by
      by_contra hge; exact hsq (Nat.pow_dvd_pow 7 (by omega))
    have : j = 1 := by omega
    simp [this]
  intro h5dvd
  -- Pick g7 ∈ P7 of order 7 and h5 ∈ N_G(P7) of order 5
  obtain ⟨g7, hg7_ord⟩ := exists_prime_orderOf_dvd_card' (G := P7) 7 (by rw [hP7_card])
  have hg7_ord_G : orderOf g7.1 = 7 := by rw [Subgroup.orderOf_coe]; exact hg7_ord
  have hg7_ord1 : orderOf g7.1.1 = 7 := by rw [Subgroup.orderOf_coe]; exact hg7_ord_G
  obtain ⟨h5, hh5_ord⟩ := exists_prime_orderOf_dvd_card'
    (G := Subgroup.normalizer (P7 : Set (AutColoring 16 c))) 5 h5dvd
  have hh5_ord_G : orderOf h5.1 = 5 := by rw [Subgroup.orderOf_coe]; exact hh5_ord
  have hh5_ord1 : orderOf h5.1.1 = 5 := by rw [Subgroup.orderOf_coe]; exact hh5_ord_G
  have hpres := normalizer_preserves_fixFinset (P := P7.toSubgroup) g7.2 hP7_card (by decide) hg7_ord_G h5.2
  have hF7_card : (fixFinset g7.1.1).card = 4 := k16_fix_card_of_order_7 hc hg7_ord1
  have hF5_card : (fixFinset h5.1.1).card = 2 := k16_fix_card_of_order_5 hc hh5_ord1
  have hfix_all := (prime_order_perm_fix_in_invariant (by decide) hh5_ord1 hpres).2 (by omega)
  have hsub : fixFinset g7.1.1 ⊆ fixFinset h5.1.1 := fun x hx => mem_fixFinset.mpr (hfix_all x hx)
  have hle := card_le_card hsub
  omega

/-- **Normalizer Lemma 2**: If `17 ∣ |AutColoring 16 c|` and `P17 : Sylow 17 (AutColoring 16 c)`,
then `Nat.card (Subgroup.normalizer (P17 : Set (AutColoring 16 c))) = 17`! -/
private lemma k16_card_normalizer_sylow17 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    (h17dvd : 17 ∣ Fintype.card (AutColoring 16 c))
    (P17 : Sylow 17 (AutColoring 16 c)) :
    Nat.card (Subgroup.normalizer (P17 : Set (AutColoring 16 c))) = 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  set N := Subgroup.normalizer (P17 : Set (AutColoring 16 c))
  have hP17_card : Nat.card P17 = 17 := by
    have hd1 : 17 ∣ Nat.card P17 := P17.dvd_card_of_dvd_card (by rwa [Nat.card_eq_fintype_card])
    have hsq : ¬ (17 ^ 2 ∣ Nat.card P17) := fun h =>
      k16_autColoring_no_sq_dvd hc (by decide)
        (dvd_trans h (by rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card P17.toSubgroup))
    obtain ⟨j, hj⟩ := P17.2.exists_card_eq
    rw [hj] at hd1 hsq ⊢
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero] at hd1
      omega
    have hj_lt2 : j < 2 := by
      by_contra hge; exact hsq (Nat.pow_dvd_pow 17 (by omega))
    have : j = 1 := by omega
    simp [this]
  have hP17_le : P17.toSubgroup ≤ N := Subgroup.le_normalizer
  have h17_dvd_N : 17 ∣ Nat.card N := by
    rw [← hP17_card]; exact Subgroup.card_dvd_of_le hP17_le
  have hN_dvd_G : Nat.card N ∣ Fintype.card (AutColoring 16 c) := by
    rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card N
  -- Show no prime q ≠ 17 divides Nat.card N
  have hno_other : ∀ q : ℕ, Nat.Prime q → q ≠ 17 → ¬ (q ∣ Nat.card N) := by
    intro q hq hq17 hqN
    have hqG : q ∣ Fintype.card (AutColoring 16 c) := dvd_trans hqN hN_dvd_G
    have hqmem := k16_autColoring_prime_dvd_mem hc hq hqG
    have hq_ndvd16 : ¬ (q ∣ 16) := by
      simp only [mem_insert, mem_singleton] at hqmem
      rcases hqmem with rfl | rfl | rfl | rfl <;> decide
    have : Fact (Nat.Prime q) := ⟨hq⟩
    obtain ⟨h, hh_ord⟩ := exists_prime_orderOf_dvd_card' (G := N) q hqN
    have hh_ordG : orderOf h.1 = q := by rw [Subgroup.orderOf_coe]; exact hh_ord
    -- Conjugation by h acts on P17 \ {1} (size 16) as a permutation of order dividing q!
    -- Since q ∤ 16, there exists a ∈ P17, a ≠ 1 with h.1 * a * h.1⁻¹ = a!
    have hex_comm : ∃ a : P17, a ≠ 1 ∧ h.1 * a.1 = a.1 * h.1 := by
      have : Fintype P17 := Fintype.ofFinite P17
      let S : Finset P17 := univ.filter (· ≠ 1)
      have hScard : S.card = 16 := by
        have h1 : S = univ \ {1} := by ext a; simp [S]
        rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, card_singleton,
            ← Nat.card_eq_fintype_card, hP17_card]
      let conjFun : P17 → P17 := fun a =>
        ⟨h.1 * a.1 * h.1⁻¹, (Subgroup.mem_normalizer_iff.mp h.2 a.1).mp a.2⟩
      have hconj_pow : ∀ m : ℕ, ∀ a : P17, (conjFun^[m] a).1 = h.1 ^ m * a.1 * (h.1 ^ m)⁻¹ := by
        intro m; induction m with
        | zero => intro a; simp
        | succ m ih =>
          intro a
          rw [Function.iterate_succ_apply']
          change h.1 * (conjFun^[m] a).1 * h.1⁻¹ = _
          rw [ih, pow_succ']
          group
      have hconj_q : ∀ a : P17, conjFun^[q] a = a := by
        intro a; apply Subtype.ext
        rw [hconj_pow q a, ← hh_ordG, pow_orderOf_eq_one, inv_one, one_mul, mul_one]
      have hconj_inj : Function.Injective conjFun := by
        intro a₁ a₂ heq
        have h1 := congr_arg Subtype.val heq
        simp only [conjFun] at h1
        exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
      have hconj_S : ∀ a ∈ S, conjFun a ∈ S := by
        intro a ha
        simp only [S, mem_filter, mem_univ, true_and] at ha ⊢
        intro h1
        apply ha
        apply Subtype.ext
        have hval := congr_arg Subtype.val h1
        simp only [conjFun, OneMemClass.coe_one] at hval
        have : h.1 * a.1 = h.1 := by
          calc h.1 * a.1 = h.1 * a.1 * h.1⁻¹ * h.1 := by group
            _ = 1 * h.1 := by rw [hval]
            _ = h.1 := one_mul _
        exact mul_left_cancel (this.trans (mul_one h.1).symm)
      -- Partition moving elements of S into q-orbits under conjFun!
      let Sfix := S.filter fun a => conjFun a = a
      let Smov := S.filter fun a => conjFun a ≠ a
      have hfix_pos : 0 < Sfix.card := by
        by_contra h0
        have hSfix0 : Sfix.card = 0 := by omega
        have hSmov_eq : Smov = S := by
          ext a; simp only [Smov, mem_filter]
          refine ⟨fun h => h.1, fun ha => ⟨ha, fun hfix => ?_⟩⟩
          have : a ∈ Sfix := mem_filter.mpr ⟨ha, hfix⟩
          have : 0 < Sfix.card := card_pos.mpr ⟨a, this⟩
          omega
        -- Build orbit partition of Smov, each orbit has size q
        let orbC : P17 → Finset P17 := fun a => (range q).image fun i => conjFun^[i] a
        have horb_inj : ∀ a ∈ Smov, ∀ i < q, ∀ j < q, conjFun^[i] a = conjFun^[j] a → i = j := by
          intro a ha i hi j hj heq
          wlog hle : i ≤ j generalizing i j
          · exact (this j hj i hi heq.symm (le_of_not_ge hle)).symm
          by_contra hne
          set d := j - i
          have hd_pos : 0 < d := by omega
          have hd_lt : d < q := by omega
          have hiter_add : ∀ r s u, conjFun^[r + s] u = conjFun^[r] (conjFun^[s] u) :=
            fun r s u => Function.iterate_add_apply conjFun r s u
          have hgd : conjFun^[d] a = a := by
            have h1 : conjFun^[j] a = conjFun^[i] (conjFun^[d] a) := by
              rw [← hiter_add, show i + d = j by omega]
            rw [h1] at heq
            exact (hconj_inj.iterate i heq).symm
          obtain ⟨u, hu⟩ := exists_mul_emod_eq_one_of_prime hq hd_pos hd_lt
          have hdm : ∀ m, conjFun^[d * m] a = a := by
            intro m; induction m with
            | zero => simp
            | succ m ih => rw [show d * (m + 1) = d + d * m by ring, hiter_add, ih, hgd]
          have h1 := hdm u
          have hmod_it : ∀ r u, conjFun^[r % q] u = conjFun^[r] u := by
            intro r u
            have hdiv : r = q * (r / q) + r % q := (Nat.div_add_mod r q).symm
            conv_rhs => rw [hdiv]
            rw [add_comm, hiter_add]
            have hqm : ∀ m v, conjFun^[q * m] v = v := by
              intro m; induction m with
              | zero => intro v; simp
              | succ m ih => intro v; rw [show q * (m + 1) = q + q * m by ring, hiter_add, hconj_q, ih]
            rw [hqm]
          rw [← hmod_it, hu] at h1
          exact (mem_filter.mp ha).2 h1
        have horb_eq : ∀ a b, b ∈ orbC a → orbC b = orbC a := by
          intro a b hb
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hb
          rw [mem_range] at hm
          have hmod_it : ∀ r u, conjFun^[r % q] u = conjFun^[r] u := by
            intro r u
            have hdiv : r = q * (r / q) + r % q := (Nat.div_add_mod r q).symm
            conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply]
            have hqm : ∀ k v, conjFun^[q * k] v = v := by
              intro k; induction k with
              | zero => intro v; simp
              | succ k ih => intro v; rw [show q * (k + 1) = q + q * k by ring, Function.iterate_add_apply, hconj_q, ih]
            rw [hqm]
          ext z; simp only [orbC, mem_image, mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨(j + m) % q, Nat.mod_lt _ hq.pos, by rw [hmod_it, Function.iterate_add_apply]⟩
          · rintro ⟨j, hj, rfl⟩
            refine ⟨(j + q - m) % q, Nat.mod_lt _ hq.pos, ?_⟩
            rw [← Function.iterate_add_apply, ← hmod_it]
            have : ((j + q - m) % q + m) % q = j := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + q - m + m = j + q by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            rw [this]
        let orbs := Smov.image orbC
        have horbs_disj : (orbs : Set (Finset P17)).PairwiseDisjoint id := by
          intro O₁ hO₁ O₂ hO₂ hne
          simp only [orbs, mem_coe, mem_image] at hO₁ hO₂
          obtain ⟨a₁, _, rfl⟩ := hO₁
          obtain ⟨a₂, _, rfl⟩ := hO₂
          rw [Function.onFun, id, disjoint_left]
          intro z hz1 hz2
          exact hne ((horb_eq a₁ z hz1).symm.trans (horb_eq a₂ z hz2))
        have hbi : orbs.biUnion id = Smov := by
          ext z; simp only [mem_biUnion, orbs, mem_image, id]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, hz⟩
            obtain ⟨i, -, rfl⟩ := mem_image.mp hz
            have hiter_S : ∀ k u, u ∈ S → conjFun^[k] u ∈ S := by
              intro k; induction k with
              | zero => intro u hu; simpa using hu
              | succ k ih => intro u hu; rw [Function.iterate_succ_apply']; exact hconj_S _ (ih u hu)
            rw [hSmov_eq]; exact hiter_S i a (hSmov_eq ▸ ha)
          · intro hz
            exact ⟨orbC z, ⟨z, hz, rfl⟩, mem_image.mpr ⟨0, mem_range.mpr hq.pos, rfl⟩⟩
        have hq_dvd_S : q ∣ S.card := by
          rw [← hSmov_eq, ← hbi, card_biUnion horbs_disj]
          have hpt : ∀ O ∈ orbs, O.card = q := by
            intro O hO
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hO
            rw [card_image_of_injOn, card_range]
            intro i hi j hj heq
            exact horb_inj a ha i (mem_range.mp (mem_coe.mp hi)) j (mem_range.mp (mem_coe.mp hj)) heq
          simp only [id]
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
          exact dvd_mul_left q orbs.card
        rw [hScard] at hq_dvd_S
        exact hq_ndvd16 hq_dvd_S
      obtain ⟨a, ha⟩ := card_pos.mp hfix_pos
      obtain ⟨haS, hfixa⟩ := mem_filter.mp ha
      refine ⟨a, (mem_filter.mp haS).2, ?_⟩
      have hval := congr_arg Subtype.val hfixa
      simp only [conjFun] at hval
      calc h.1 * a.1 = h.1 * a.1 * h.1⁻¹ * h.1 := by group
        _ = a.1 * h.1 := by rw [hval]
    obtain ⟨a, ha_ne1, hcomm⟩ := hex_comm
    -- Now map to S_17 via injective colorPermHom!
    let colHom := colorPermHom (by decide : 0 < 16) hc
    have hinj := k16_colorPermHom_injective hc
    let σ := colHom a.1
    let τ := colHom h.1
    have ha_ord : orderOf a.1 = 17 := by
      have hd : orderOf a ∣ 17 := by
        have hd1 : orderOf a ∣ Nat.card P17.toSubgroup := orderOf_dvd_natCard a
        rwa [hP17_card] at hd1
      have hne1 : orderOf a ≠ 1 := fun h1 => ha_ne1 (orderOf_eq_one_iff.mp h1)
      have hord_a : orderOf a = 17 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hd with h1 | h17
        · exact absurd h1 hne1
        · exact h17
      rw [Subgroup.orderOf_coe]; exact hord_a
    have hσ_ord : orderOf σ = 17 := by
      rw [← ha_ord]; exact orderOf_injective colHom hinj a.1
    have hτ_ord : orderOf τ = q := by
      rw [← hh_ordG]; exact orderOf_injective colHom hinj h.1
    have hστ : τ * σ = σ * τ := by
      rw [← map_mul, ← map_mul, hcomm]
    -- σ is a 17-cycle on Fin 17 (since orderOf σ = 17 and Fin 17 has 17 elements)
    have hσ_trans : ∀ x : Fin 17, ∃ i : ℕ, i < 17 ∧ (σ ^ i) 0 = x := by
      have hσ_ne1 : σ ≠ 1 := by intro h1; rw [h1, orderOf_one] at hσ_ord; omega
      have hdec := prime_order_cycle_decomp (by decide : Nat.Prime 17) hσ_ord
      have hc_pos : 1 ≤ (cycleOrbits σ 17).card := by
        by_contra h0
        have hc0 : (cycleOrbits σ 17).card = 0 := by omega
        have hfeq : (fixFinset σ).card = 17 := by rw [hc0, zero_mul, zero_add] at hdec; exact hdec
        have hFuniv : fixFinset σ = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfeq)
        apply hσ_ne1
        exact Equiv.ext fun x => mem_fixFinset.mp (by rw [hFuniv]; exact mem_univ x)
      have hf0 : (fixFinset σ).card = 0 := by omega
      have h0move : σ 0 ≠ 0 := by
        intro h0; have : 0 ∈ fixFinset σ := mem_fixFinset.mpr h0
        have : 0 < (fixFinset σ).card := card_pos.mpr ⟨0, this⟩; omega
      have horb17 : (orbitSet σ 17 0).card = 17 := orbitSet_card_eq (by decide) hσ_ord h0move
      have horb_univ : orbitSet σ 17 0 = univ :=
        eq_univ_of_card _ (by rw [Fintype.card_fin]; exact horb17)
      intro x
      have hx : x ∈ orbitSet σ 17 0 := by rw [horb_univ]; exact mem_univ x
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact ⟨i, mem_range.mp hi, rfl⟩
    obtain ⟨m, _, hm⟩ := hσ_trans (τ 0)
    have hτ_eq : τ = σ ^ m := by
      apply Equiv.ext; intro x
      obtain ⟨i, _, rfl⟩ := hσ_trans x
      have hcomm_i : τ * σ ^ i = σ ^ i * τ := Commute.pow_right hστ i
      have h1 : τ ((σ ^ i) 0) = (σ ^ i) (τ 0) := by
        have := Equiv.Perm.congr_fun hcomm_i 0
        simpa [Equiv.Perm.mul_apply] using this
      rw [h1, ← hm]
      have hcomm_im : σ ^ i * σ ^ m = σ ^ m * σ ^ i := by rw [← pow_add, ← pow_add, Nat.add_comm i m]
      have := Equiv.Perm.congr_fun hcomm_im 0
      simpa [Equiv.Perm.mul_apply] using this
    have hτ_dvd17 : orderOf τ ∣ 17 := by
      rw [hτ_eq, ← hσ_ord]; exact orderOf_pow_dvd m
    rw [hτ_ord] at hτ_dvd17
    have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hτ_dvd17
    exact hq17 this
  -- Since 17 ∣ Nat.card N, 17^2 ∤ Nat.card N, and no other prime divides Nat.card N, Nat.card N = 17!
  obtain ⟨k, hk⟩ := h17_dvd_N
  have hk_eq1 : k = 1 := by
    by_contra hne
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      have : 0 < Nat.card N := Nat.card_pos
      omega
    have hk_gt1 : 1 < k := by omega
    set q := k.minFac
    have hq : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
    have hq_dvd_N : q ∣ Nat.card N := by rw [hk]; exact dvd_mul_of_dvd_right hq_dvd_k 17
    by_cases hq17 : q = 17
    · rw [hq17] at hq_dvd_k
      obtain ⟨u, hu⟩ := hq_dvd_k
      have h17sq : 17 ^ 2 ∣ Fintype.card (AutColoring 16 c) :=
        dvd_trans ⟨u, by rw [hk, hu]; ring⟩ hN_dvd_G
      exact k16_autColoring_no_sq_dvd hc (by decide) h17sq
    · exact hno_other q hq hq17 hq_dvd_N
  rw [hk, hk_eq1, mul_one]

/-- Counting elements of prime order `p` across distinct Sylow `p`-subgroups of prime order `p`:
`Nat.card (Sylow p G) * (p - 1) ≤ (univ.filter fun g : G => orderOf g = p).card`. -/
private lemma card_sylow_mul_pred_le_orderOf_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : Nat.Prime p) (hcardP : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ (univ.filter fun g : G => orderOf g = p).card := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  have : DecidableEq (Sylow p G) := Classical.decEq (Sylow p G)
  let f : Sylow p G → Finset G := fun P =>
    ((Fintype.ofFinite P).elems.image fun x : P => (x : G)).erase 1
  have hmem_f : ∀ (P : Sylow p G) (g : G), g ∈ f P ↔ g ∈ (P : Subgroup G) ∧ g ≠ 1 := by
    intro P g
    simp only [f, mem_erase, mem_image]
    constructor
    · rintro ⟨hne1, ⟨x, -, rfl⟩⟩
      exact ⟨x.2, hne1⟩
    · rintro ⟨hgP, hne1⟩
      exact ⟨hne1, ⟨⟨g, hgP⟩, (Fintype.ofFinite P).complete _, rfl⟩⟩
  have hf_card : ∀ P : Sylow p G, (f P).card = p - 1 := by
    intro P
    have h1mem : (1 : G) ∈ (Fintype.ofFinite P).elems.image (fun x : P => (x : G)) :=
      mem_image.mpr ⟨1, (Fintype.ofFinite P).complete _, rfl⟩
    rw [card_erase_of_mem h1mem, card_image_of_injective _ Subtype.val_injective]
    have hPcard : (Fintype.ofFinite P).elems.card = p := by
      change @Fintype.card P (Fintype.ofFinite P) = p
      rw [← @Nat.card_eq_fintype_card P (Fintype.ofFinite P), hcardP P]
    rw [hPcard]
  have hf_disj : ((univ : Finset (Sylow p G)) : Set (Sylow p G)).PairwiseDisjoint f := by
    intro P _ Q _ hne
    rw [Function.onFun, disjoint_left]
    intro g hgP hgQ
    obtain ⟨hP, hne1⟩ := (hmem_f P g).mp hgP
    obtain ⟨hQ, _⟩ := (hmem_f Q g).mp hgQ
    have hle : Subgroup.zpowers g ≤ P.toSubgroup := Subgroup.zpowers_le.mpr hP
    have hleQ : Subgroup.zpowers g ≤ Q.toSubgroup := Subgroup.zpowers_le.mpr hQ
    have hord_dvd : orderOf g ∣ p := by
      have h1 : orderOf (⟨g, hP⟩ : P.toSubgroup) ∣ Nat.card P.toSubgroup :=
        orderOf_dvd_natCard (⟨g, hP⟩ : P.toSubgroup)
      rw [← Subgroup.orderOf_coe] at h1
      exact (hcardP P) ▸ h1
    have hord_eq : orderOf g = p := by
      rcases (Nat.dvd_prime hp).mp hord_dvd with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hne1
      · exact hp'
    have hcard_z : Nat.card (Subgroup.zpowers g) = p := by rw [Nat.card_zpowers, hord_eq]
    have heqP : Subgroup.zpowers g = P.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcardP P, hcard_z])
    have heqQ : Subgroup.zpowers g = Q.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge hleQ (by rw [hcardP Q, hcard_z])
    exact hne (Sylow.ext (heqP.symm.trans heqQ))
  have hf_sub : (univ : Finset (Sylow p G)).biUnion f ⊆ univ.filter fun g : G => orderOf g = p := by
    intro g hg
    obtain ⟨P, -, hgP⟩ := mem_biUnion.mp hg
    obtain ⟨hmem, hne1⟩ := (hmem_f P g).mp hgP
    refine mem_filter.mpr ⟨mem_univ g, ?_⟩
    have hord_dvd : orderOf g ∣ p := by
      have h1 : orderOf (⟨g, hmem⟩ : P.toSubgroup) ∣ Nat.card P.toSubgroup :=
        orderOf_dvd_natCard (⟨g, hmem⟩ : P.toSubgroup)
      rw [← Subgroup.orderOf_coe] at h1
      exact (hcardP P) ▸ h1
    rcases (Nat.dvd_prime hp).mp hord_dvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact hp'
  have hle := card_le_card hf_sub
  rw [card_biUnion hf_disj, sum_congr rfl (fun P _ => hf_card P), sum_const, smul_eq_mul,
      card_univ, ← Nat.card_eq_fintype_card] at hle
  exact hle

/-- **MAIN ORDER-CANDIDATE THEOREM FOR `k = 16`**:
For EVERY admissible 17-colouring `c` of `J(32, 16)`:
`|AutColoring 16 c| ∈ {1, 3, 5, 7, 15, 17, 21}` (realizability of any candidate remains open). -/
theorem k16_autColoring_card_mem {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c) :
    Fintype.card (AutColoring 16 c) ∈ ({1, 3, 5, 7, 15, 17, 21} : Finset ℕ) := by
  set G := AutColoring 16 c
  set N := Fintype.card G with hN_def
  have hNdvd : N ∣ 1785 := k16_autColoring_dvd_1785 hc
  have hNpos : 0 < N := Fintype.card_pos
  -- Helper: every Sylow p-subgroup has card p when p ∣ N
  have hsylow_card : ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ N →
      ∀ P : Sylow p G, Nat.card P = p := by
    intro p hp hpN P
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hd1 : p ∣ Nat.card P := P.dvd_card_of_dvd_card (by rwa [Nat.card_eq_fintype_card])
    have hsq : ¬ (p ^ 2 ∣ Nat.card P) := fun h =>
      k16_autColoring_no_sq_dvd hc hp
        (dvd_trans h (by rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card P.toSubgroup))
    obtain ⟨j, hj⟩ := P.2.exists_card_eq
    rw [hj] at hd1 hsq ⊢
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero] at hd1
      exact hp.ne_one (Nat.dvd_one.mp hd1)
    have hj_lt2 : j < 2 := by
      by_contra hge; exact hsq (Nat.pow_dvd_pow p (by omega))
    have : j = 1 := by omega
    simp [this]
  -- Case 1: 17 ∣ N → n_17 = N / 17 ≡ 1 [MOD 17]
  by_cases h17 : 17 ∣ N
  · have : Fact (Nat.Prime 17) := ⟨by decide⟩
    obtain ⟨P17⟩ := (Sylow.nonempty : Nonempty (Sylow 17 G))
    have hN17 : Nat.card (Subgroup.normalizer (P17 : Set G)) = 17 :=
      k16_card_normalizer_sylow17 hc h17 P17
    have hmul : Nat.card (Sylow 17 G) * 17 = N := by
      have h1 := Subgroup.index_mul_card (Subgroup.normalizer (P17 : Set G))
      rw [← P17.card_eq_index_normalizer, hN17, Nat.card_eq_fintype_card (α := G)] at h1
      exact h1
    have hmod17 : Nat.card (Sylow 17 G) % 17 = 1 := by
      have h1 := card_sylow_modEq_one 17 G
      change Nat.card (Sylow 17 G) % 17 = 1 % 17 at h1
      simpa using h1
    -- Since N ∣ 1785 and 17 ∣ N, N / 17 ∣ 105; only 1 and 35 are ≡ 1 [MOD 17]!
    obtain ⟨m, hm⟩ := h17
    have hm_eq : Nat.card (Sylow 17 G) = m := by omega
    have hm_dvd : m ∣ 105 :=
      (Nat.mul_dvd_mul_iff_left (by decide : 0 < 17)).mp (by rw [← hm]; exact hNdvd)
    have hm_le : m ≤ 105 := Nat.le_of_dvd (by decide) hm_dvd
    have hm_1_or_35 : m = 1 ∨ m = 35 := by
      have hm_mod : m % 17 = 1 := hm_eq ▸ hmod17
      interval_cases m <;> omega
    rcases hm_1_or_35 with rfl | rfl
    · have hN17_eq : N = 17 := by omega
      rw [hN17_eq]; decide
    · -- N = 595 = 5 * 7 * 17: impossible via n_17 = 35 (560 order-17 elems) + n_7 = 1 (contradicts Lemma 1)!
      exfalso
      have hN595 : N = 595 := by omega
      have h7 : 7 ∣ N := by rw [hN595]; decide
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      obtain ⟨P7⟩ := (Sylow.nonempty : Nonempty (Sylow 7 G))
      have hP7c : Nat.card P7 = 7 := hsylow_card 7 (by decide) h7 P7
      have hn7_dvd : Nat.card (Sylow 7 G) ∣ 85 := by
        have h1 := P7.card_dvd_index
        have hidx : P7.index = 85 := by
          have := Subgroup.index_mul_card P7.toSubgroup
          rw [hP7c, Nat.card_eq_fintype_card (α := G), ← hN_def, hN595] at this; omega
        rwa [hidx] at h1
      have hn7_mod : Nat.card (Sylow 7 G) % 7 = 1 := by
        have h1 := card_sylow_modEq_one 7 G
        change Nat.card (Sylow 7 G) % 7 = 1 % 7 at h1
        simpa using h1
      have hn7_le : Nat.card (Sylow 7 G) ≤ 85 := Nat.le_of_dvd (by decide) hn7_dvd
      have hn7_1_or_85 : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 85 := by
        set x := Nat.card (Sylow 7 G)
        interval_cases x <;> omega
      rcases hn7_1_or_85 with hn7_1 | hn7_85
      · -- n_7 = 1 ⇒ |N_G(P_7)| = 595, so 5 ∣ |N_G(P_7)|, contradicting Lemma 1!
        have hnorm595 : Nat.card (Subgroup.normalizer (P7 : Set G)) = 595 := by
          have := Subgroup.index_mul_card (Subgroup.normalizer (P7 : Set G))
          rw [← P7.card_eq_index_normalizer, hn7_1, one_mul, Nat.card_eq_fintype_card (α := G),
              ← hN_def, hN595] at this
          exact this
        exact k16_five_ndvd_normalizer_sylow7 hc h7 P7 (by rw [hnorm595]; decide)
      · -- n_7 = 85 and n_17 = 35 ⇒ 35 * 16 + 85 * 6 = 1070 ≤ 595!
        have h17' : 17 ∣ N := by rw [hN595]; decide
        have hc17 := card_sylow_mul_pred_le_orderOf_eq (G := G) (p := 17) (by decide)
          (hsylow_card 17 (by decide) h17')
        have hc7 := card_sylow_mul_pred_le_orderOf_eq (G := G) (p := 7) (by decide)
          (hsylow_card 7 (by decide) h7)
        have hdisj : Disjoint (univ.filter fun g : G => orderOf g = 17)
            (univ.filter fun g : G => orderOf g = 7) := by
          rw [disjoint_left]; intro g h1 h2
          have ho1 : orderOf g = 17 := (mem_filter.mp h1).2
          have ho2 : orderOf g = 7 := (mem_filter.mp h2).2
          omega
        have hsum_le : (univ.filter fun g : G => orderOf g = 17).card +
            (univ.filter fun g : G => orderOf g = 7).card ≤ N := by
          rw [← card_union_of_disjoint hdisj]
          exact card_le_univ _
        omega
  · -- Case 2: 17 ∤ N ⇒ N ∣ 105; only 35 and 105 need exclusion!
    have hN105 : N ∣ 105 := by
      have hcop : Nat.Coprime N 17 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h17 |>.symm
      exact hcop.dvd_of_dvd_mul_right (by simpa using hNdvd)
    have hN_le : N ≤ 105 := Nat.le_of_dvd (by decide) hN105
    have hN_cases : N ∈ ({1, 3, 5, 7, 15, 21} : Finset ℕ) ∨ N = 35 ∨ N = 105 := by
      interval_cases N <;> first | (left; decide) | (right; left; rfl) | (right; right; rfl) | omega
    rcases hN_cases with hgood | h35 | h105
    · simp only [mem_insert, mem_singleton] at hgood ⊢
      rcases hgood with h | h | h | h | h | h <;> simp [h]
    · -- N = 35: n_7 = 1 ⇒ 5 ∣ |N_G(P_7)|, contradicting Lemma 1!
      exfalso
      have h7 : 7 ∣ N := by rw [h35]; decide
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      obtain ⟨P7⟩ := (Sylow.nonempty : Nonempty (Sylow 7 G))
      have hP7c : Nat.card P7 = 7 := hsylow_card 7 (by decide) h7 P7
      have hn7_dvd : Nat.card (Sylow 7 G) ∣ 5 := by
        have h1 := P7.card_dvd_index
        have hidx : P7.index = 5 := by
          have := Subgroup.index_mul_card P7.toSubgroup
          rw [hP7c, Nat.card_eq_fintype_card (α := G), ← hN_def, h35] at this; omega
        rwa [hidx] at h1
      have hn7_mod : Nat.card (Sylow 7 G) % 7 = 1 := by
        have h1 := card_sylow_modEq_one 7 G
        change Nat.card (Sylow 7 G) % 7 = 1 % 7 at h1
        simpa using h1
      have hn7_le : Nat.card (Sylow 7 G) ≤ 5 := Nat.le_of_dvd (by decide) hn7_dvd
      have hn7_1 : Nat.card (Sylow 7 G) = 1 := by omega
      have hnorm35 : Nat.card (Subgroup.normalizer (P7 : Set G)) = 35 := by
        have := Subgroup.index_mul_card (Subgroup.normalizer (P7 : Set G))
        rw [← P7.card_eq_index_normalizer, hn7_1, one_mul, Nat.card_eq_fintype_card (α := G),
            ← hN_def, h35] at this
        exact this
      exact k16_five_ndvd_normalizer_sylow7 hc h7 P7 (by rw [hnorm35]; decide)
    · -- N = 105 = 3 * 5 * 7: n_7 ∈ {1, 15} and n_5 ∈ {1, 21}; cannot have (15, 21) by counting,
      -- n_7 = 1 kills directly by Lemma 1, and n_5 = 1 ⇒ P_7 centralizes P_5 ⇒ 5 ∣ |N_G(P_7)|!
      exfalso
      have h7 : 7 ∣ N := by rw [h105]; decide
      have h5 : 5 ∣ N := by rw [h105]; decide
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      obtain ⟨P7⟩ := (Sylow.nonempty : Nonempty (Sylow 7 G))
      obtain ⟨P5⟩ := (Sylow.nonempty : Nonempty (Sylow 5 G))
      have hP7c : Nat.card P7 = 7 := hsylow_card 7 (by decide) h7 P7
      have hP5c : Nat.card P5 = 5 := hsylow_card 5 (by decide) h5 P5
      have hn7_dvd : Nat.card (Sylow 7 G) ∣ 15 := by
        have h1 := P7.card_dvd_index
        have hidx : P7.index = 15 := by
          have := Subgroup.index_mul_card P7.toSubgroup
          rw [hP7c, Nat.card_eq_fintype_card (α := G), ← hN_def, h105] at this; omega
        rwa [hidx] at h1
      have hn7_mod : Nat.card (Sylow 7 G) % 7 = 1 := by
        have h1 := card_sylow_modEq_one 7 G
        change Nat.card (Sylow 7 G) % 7 = 1 % 7 at h1; simpa using h1
      have hn5_dvd : Nat.card (Sylow 5 G) ∣ 21 := by
        have h1 := P5.card_dvd_index
        have hidx : P5.index = 21 := by
          have := Subgroup.index_mul_card P5.toSubgroup
          rw [hP5c, Nat.card_eq_fintype_card (α := G), ← hN_def, h105] at this; omega
        rwa [hidx] at h1
      have hn5_mod : Nat.card (Sylow 5 G) % 5 = 1 := by
        have h1 := card_sylow_modEq_one 5 G
        change Nat.card (Sylow 5 G) % 5 = 1 % 5 at h1; simpa using h1
      have hn7_cases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15 := by
        have hle := Nat.le_of_dvd (by decide) hn7_dvd
        set x := Nat.card (Sylow 7 G)
        interval_cases x <;> omega
      have hn5_cases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21 := by
        have hle := Nat.le_of_dvd (by decide) hn5_dvd
        set x := Nat.card (Sylow 5 G)
        interval_cases x <;> omega
      rcases hn7_cases with hn7_1 | hn7_15
      · have hnorm105 : Nat.card (Subgroup.normalizer (P7 : Set G)) = 105 := by
          have := Subgroup.index_mul_card (Subgroup.normalizer (P7 : Set G))
          rw [← P7.card_eq_index_normalizer, hn7_1, one_mul, Nat.card_eq_fintype_card (α := G),
              ← hN_def, h105] at this
          exact this
        exact k16_five_ndvd_normalizer_sylow7 hc h7 P7 (by rw [hnorm105]; decide)
      · rcases hn5_cases with hn5_1 | hn5_21
        · -- P5 is normal! So g7 ∈ P7 acts on P5 (size 5) fixing 1 and 4 non-identity elements;
          -- since 7 > 4, g7 fixes EVERY element of P5 (i.e. P5 commutes with g7, so P5 ≤ N_G(P7))!
          have hnormP5 : Subgroup.normalizer (P5 : Set G) = ⊤ := by
            have hidx1 : (Subgroup.normalizer (P5 : Set G)).index = 1 := by
              rw [← P5.card_eq_index_normalizer, hn5_1]
            exact Subgroup.index_eq_one.mp hidx1
          obtain ⟨g7, hg7_ord⟩ := exists_prime_orderOf_dvd_card' (G := P7) 7 (by rw [hP7c])
          have hg7_ordG : orderOf g7.1 = 7 := by rw [Subgroup.orderOf_coe]; exact hg7_ord
          obtain ⟨g5, hg5_ord⟩ := exists_prime_orderOf_dvd_card' (G := P5) 5 (by rw [hP5c])
          have hg5_ordG : orderOf g5.1 = 5 := by rw [Subgroup.orderOf_coe]; exact hg5_ord
          -- Conjugation by g7.1 on P5 has orbits of size 1 or 7; since |P5| = 5 < 7, every a ∈ P5 is fixed!
          have hcomm57 : g5.1 * g7.1 = g7.1 * g5.1 := by
            have : Fintype P5 := Fintype.ofFinite P5
            let f7 : P5 → P5 := fun a =>
              ⟨g7.1 * a.1 * g7.1⁻¹,
                (Subgroup.mem_normalizer_iff.mp (by rw [hnormP5]; trivial : g7.1 ∈ Subgroup.normalizer (P5 : Set G)) a.1).mp a.2⟩
            have hf7_pow : ∀ m : ℕ, ∀ a : P5, (f7^[m] a).1 = g7.1 ^ m * a.1 * (g7.1 ^ m)⁻¹ := by
              intro m; induction m with
              | zero => intro a; simp
              | succ m ih =>
                intro a; rw [Function.iterate_succ_apply']
                change g7.1 * (f7^[m] a).1 * g7.1⁻¹ = _
                rw [ih, pow_succ']; group
            have hf7_7 : ∀ a : P5, f7^[7] a = a := by
              intro a; apply Subtype.ext
              have hg7_7 : g7.1 ^ 7 = 1 := by
                have hpow := pow_orderOf_eq_one g7.1
                rwa [hg7_ordG] at hpow
              rw [hf7_pow 7 a, hg7_7, inv_one, one_mul, mul_one]
            have hf7_inj : Function.Injective f7 := by
              intro a₁ a₂ heq
              have h1 := congr_arg Subtype.val heq
              simp only [f7] at h1
              exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
            have hfix_g5 : f7 g5 = g5 := by
              by_contra hmove
              -- The 7 iterates f7^[0..6] g5 are pairwise distinct, impossible in a 5-element type P5!
              have hinj7 : Set.InjOn (fun i : ℕ => f7^[i] g5) (range 7 : Set ℕ) := by
                intro i hi j hj heq
                rw [mem_coe, mem_range] at hi hj
                wlog hle : i ≤ j generalizing i j
                · exact (this hj hi heq.symm (le_of_not_ge hle)).symm
                by_contra hne
                set d := j - i
                have hd_pos : 0 < d := by omega
                have hd_lt : d < 7 := by omega
                have hgd : f7^[d] g5 = g5 := by
                  have h1 : f7^[j] g5 = f7^[i] (f7^[d] g5) := by
                    rw [← Function.iterate_add_apply, show i + d = j by omega]
                  dsimp only at heq
                  rw [h1] at heq
                  exact (hf7_inj.iterate i heq).symm
                obtain ⟨u, hu⟩ := exists_mul_emod_eq_one_of_prime (by decide : Nat.Prime 7) hd_pos hd_lt
                have hdm : ∀ m, f7^[d * m] g5 = g5 := by
                  intro m; induction m with
                  | zero => simp
                  | succ m ih => rw [show d * (m + 1) = d + d * m by ring, Function.iterate_add_apply, ih, hgd]
                have h1 := hdm u
                have hmod_it : ∀ r v, f7^[r % 7] v = f7^[r] v := by
                  intro r v
                  have hdiv : r = 7 * (r / 7) + r % 7 := (Nat.div_add_mod r 7).symm
                  conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply]
                  have h7m : ∀ k w, f7^[7 * k] w = w := by
                    intro k; induction k with
                    | zero => intro w; simp
                    | succ k ih => intro w; rw [show 7 * (k + 1) = 7 + 7 * k by ring, Function.iterate_add_apply, hf7_7, ih]
                  rw [h7m]
                rw [← hmod_it, hu] at h1
                exact hmove h1
              have hcard7 : ((range 7).image fun i => f7^[i] g5).card = 7 := by
                rw [card_image_of_injOn hinj7, card_range]
              have hle5 : ((range 7).image fun i => f7^[i] g5).card ≤ Fintype.card P5 := card_le_univ _
              rw [← Nat.card_eq_fintype_card, hP5c, hcard7] at hle5
              omega
            have hval := congr_arg Subtype.val hfix_g5
            simp only [f7] at hval
            symm
            calc g7.1 * g5.1 = g7.1 * g5.1 * g7.1⁻¹ * g7.1 := by group
              _ = g5.1 * g7.1 := by rw [hval]
          -- Since g5 commutes with g7 and P7 = zpowers g7.1, g5 ∈ N_G(P7), so 5 ∣ |N_G(P7)|!
          have hg5_norm : g5.1 ∈ Subgroup.normalizer (P7 : Set G) := by
            have hzpow : Subgroup.zpowers g7.1 = P7.toSubgroup := by
              have hle : Subgroup.zpowers g7.1 ≤ P7.toSubgroup := Subgroup.zpowers_le.mpr g7.2
              exact Subgroup.eq_of_le_of_card_ge hle (by rw [hP7c, Nat.card_zpowers, hg7_ordG])
            apply Subgroup.mem_normalizer_iff.mpr
            intro x
            have hcomm_x : ∀ y ∈ P7.toSubgroup, g5.1 * y * g5.1⁻¹ = y := by
              intro y hy
              rw [← hzpow] at hy
              obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
              have hcm : Commute g5.1 (g7.1 ^ m) := Commute.zpow_right hcomm57 m
              rw [hcm.eq]; group
            constructor
            · intro hx; rwa [hcomm_x x hx]
            · intro hx
              have h1 := hcomm_x (g5.1 * x * g5.1⁻¹) hx
              have h2 : g5.1⁻¹ * (g5.1 * x * g5.1⁻¹) * g5.1 = x := by group
              have hcomm_inv : g5.1⁻¹ * (g5.1 * x * g5.1⁻¹) * g5.1 = g5.1 * x * g5.1⁻¹ := by
                have h3 : g5.1 * (g5.1 * x * g5.1⁻¹) = (g5.1 * x * g5.1⁻¹) * g5.1 := by
                  calc g5.1 * (g5.1 * x * g5.1⁻¹) = (g5.1 * (g5.1 * x * g5.1⁻¹) * g5.1⁻¹) * g5.1 := by group
                    _ = (g5.1 * x * g5.1⁻¹) * g5.1 := by rw [h1]
                calc g5.1⁻¹ * (g5.1 * x * g5.1⁻¹) * g5.1 = g5.1⁻¹ * (g5.1 * (g5.1 * x * g5.1⁻¹)) := by
                      rw [mul_assoc, ← h3]
                  _ = g5.1 * x * g5.1⁻¹ := by group
              rwa [← h2, hcomm_inv]
          have h5_dvd_norm : 5 ∣ Nat.card (Subgroup.normalizer (P7 : Set G)) := by
            have hord5 : orderOf (⟨g5.1, hg5_norm⟩ : Subgroup.normalizer (P7 : Set G)) = 5 := by
              rw [← Subgroup.orderOf_coe]; exact hg5_ordG
            rw [← hord5]; exact orderOf_dvd_natCard _
          exact k16_five_ndvd_normalizer_sylow7 hc h7 P7 h5_dvd_norm
        · -- n_7 = 15 and n_5 = 21 ⇒ 15 * 6 + 21 * 4 = 174 ≤ 105!
          have hc7 := card_sylow_mul_pred_le_orderOf_eq (G := G) (p := 7) (by decide)
            (hsylow_card 7 (by decide) h7)
          have hc5 := card_sylow_mul_pred_le_orderOf_eq (G := G) (p := 5) (by decide)
            (hsylow_card 5 (by decide) h5)
          have hdisj : Disjoint (univ.filter fun g : G => orderOf g = 7)
              (univ.filter fun g : G => orderOf g = 5) := by
            rw [disjoint_left]; intro g h1 h2
            have ho1 : orderOf g = 7 := (mem_filter.mp h1).2
            have ho2 : orderOf g = 5 := (mem_filter.mp h2).2
            omega
          have hsum_le : (univ.filter fun g : G => orderOf g = 7).card +
              (univ.filter fun g : G => orderOf g = 5).card ≤ N := by
            rw [← card_union_of_disjoint hdisj]
            exact card_le_univ _
          omega

/-- Corollary: `|AutColoring 16 c| ≤ 21` for EVERY admissible 17-colouring `c` of `J(32, 16)`. -/
theorem k16_autColoring_card_le_21 {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c) :
    Fintype.card (AutColoring 16 c) ≤ 21 := by
  have hmem := k16_autColoring_card_mem hc
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> omega

/-- **Noncommutativity at Order 21**: if `|AutColoring 16 c| = 21`, then `AutColoring 16 c`
is NOT abelian (ruling out cyclic `C_21`). -/
theorem k16_autColoring_card21_nonabelian {c : KSub 32 16 → Fin 17} (hc : IsAdmissible 16 c)
    (h21 : Fintype.card (AutColoring 16 c) = 21) :
    ∃ a b : AutColoring 16 c, a * b ≠ b * a := by
  by_contra hab
  push Not at hab
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g7, hg7_ord⟩ := exists_prime_orderOf_dvd_card (G := AutColoring 16 c) 7
    (by rw [h21]; decide)
  obtain ⟨g3, hg3_ord⟩ := exists_prime_orderOf_dvd_card (G := AutColoring 16 c) 3
    (by rw [h21]; decide)
  have hg7_ord1 : orderOf g7.1 = 7 := by rw [Subgroup.orderOf_coe]; exact hg7_ord
  have hg3_ord1 : orderOf g3.1 = 3 := by rw [Subgroup.orderOf_coe]; exact hg3_ord
  have hcomm : g3.1 * g7.1 = g7.1 * g3.1 := congr_arg Subtype.val (hab g3 g7)
  -- g3 permutes the 4 nontrivial 7-cycles of g7; since 3 ∤ 4, g3 fixes some 7-cycle O setwise!
  have hF7_card : (fixFinset g7.1).card = 4 := k16_fix_card_of_order_7 hc hg7_ord1
  have hF3_card : (fixFinset g3.1).card = 2 := k16_fix_card_of_order_3 hc hg3_ord1
  have hdec7 := prime_order_cycle_decomp (by decide : Nat.Prime 7) hg7_ord1
  have hO_card : (cycleOrbits g7.1 7).card = 4 := by omega
  -- Action of g3 on cycleOrbits g7.1 7: O ↦ O.map g3.1.toEmbedding
  have hmap_orb : ∀ x : Fin 32, (orbitSet g7.1 7 x).map g3.1.toEmbedding = orbitSet g7.1 7 (g3.1 x) := by
    intro x; ext y
    simp only [orbitSet, mem_map, mem_image, mem_range, Equiv.toEmbedding_apply]
    have hcomm_i : ∀ i : ℕ, g3.1 ((g7.1 ^ i) x) = (g7.1 ^ i) (g3.1 x) := by
      intro i
      have hc' : g3.1 * g7.1 ^ i = g7.1 ^ i * g3.1 := Commute.pow_right hcomm i
      simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun hc' x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (hcomm_i i).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨(g7.1 ^ i) x, ⟨i, hi, rfl⟩, hcomm_i i⟩
  have hmap_mem : ∀ O ∈ cycleOrbits g7.1 7, O.map g3.1.toEmbedding ∈ cycleOrbits g7.1 7 := by
    intro O hO
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
    rw [hmap_orb x]
    refine mem_image.mpr ⟨g3.1 x, mem_filter.mpr ⟨mem_univ _, fun hfix => ?_⟩, rfl⟩
    have h1 : g3.1 (g7.1 x) = g3.1 x := by
      have := Equiv.Perm.congr_fun hcomm x
      simpa [Equiv.Perm.mul_apply, hfix] using this
    exact (mem_filter.mp hx).2 (g3.1.injective h1)
  -- Since (cycleOrbits g7.1 7).card = 4 and 3 ∤ 4, some O ∈ cycleOrbits g7.1 7 satisfies O.map g3.1 = O!
  have hex_fix_O : ∃ O ∈ cycleOrbits g7.1 7, O.map g3.1.toEmbedding = O := by
    by_contra hnone
    push Not at hnone
    have hg3_3 : g3.1 ^ 3 = 1 := by rw [← hg3_ord1]; exact pow_orderOf_eq_one g3.1
    let step : Finset (Fin 32) → Finset (Fin 32) := fun O => O.map g3.1.toEmbedding
    have hstep3 : ∀ O, step (step (step O)) = O := by
      intro O; ext y
      simp only [step, mem_map, Equiv.toEmbedding_apply]
      have h3 : ∀ a, g3.1 (g3.1 (g3.1 a)) = a := fun a => by
        have := Equiv.Perm.congr_fun hg3_3 a
        simpa [pow_succ, Equiv.Perm.mul_apply] using this
      constructor
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; rwa [h3 a]
      · intro hy; exact ⟨g3.1 (g3.1 y), ⟨g3.1 y, ⟨y, hy, rfl⟩, rfl⟩, h3 y⟩
    -- Partition cycleOrbits g7.1 7 into 3-element sets {O, step O, step (step O)}
    let tri : Finset (Fin 32) → Finset (Finset (Fin 32)) := fun O => {O, step O, step (step O)}
    have htri3 : ∀ O ∈ cycleOrbits g7.1 7, (tri O).card = 3 := by
      intro O hO
      have h1 : O ≠ step O := (hnone O hO).symm
      have h2 : step O ≠ step (step O) := (hnone (step O) (hmap_mem O hO)).symm
      have h3 : O ≠ step (step O) := by
        intro heq
        have := congr_arg step heq
        rw [hstep3 O] at this
        exact h1 this.symm
      dsimp only [tri]
      rw [card_insert_of_notMem (by simp [h1, h3]), card_insert_of_notMem (by simp [h2]), card_singleton]
    have htri_eq : ∀ O₁ O₂, O₂ ∈ tri O₁ → tri O₂ = tri O₁ := by
      intro O₁ O₂ hmem
      simp only [tri, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rfl
      · ext Z; simp only [tri, hstep3, mem_insert, mem_singleton]; tauto
      · ext Z; simp only [tri, hstep3, mem_insert, mem_singleton]; tauto
    let tris := (cycleOrbits g7.1 7).image tri
    have hdisj : (tris : Set (Finset (Finset (Fin 32)))).PairwiseDisjoint id := by
      intro T₁ hT₁ T₂ hT₂ hne
      simp only [tris, mem_coe, mem_image] at hT₁ hT₂
      obtain ⟨O₁, _, rfl⟩ := hT₁
      obtain ⟨O₂, _, rfl⟩ := hT₂
      rw [Function.onFun, id, disjoint_left]
      intro Z h1 h2
      exact hne ((htri_eq O₁ Z h1).symm.trans (htri_eq O₂ Z h2))
    have hbi : tris.biUnion id = cycleOrbits g7.1 7 := by
      ext Z; simp only [mem_biUnion, tris, mem_image, id]
      constructor
      · rintro ⟨_, ⟨O, hO, rfl⟩, hZ⟩
        simp only [tri, mem_insert, mem_singleton] at hZ
        rcases hZ with rfl | rfl | rfl
        · exact hO
        · exact hmap_mem O hO
        · exact hmap_mem _ (hmap_mem O hO)
      · intro hZ
        exact ⟨tri Z, ⟨Z, hZ, rfl⟩, by simp [tri]⟩
    have h3dvd4 : 3 ∣ 4 := by
      rw [← hO_card, ← hbi, card_biUnion hdisj]
      have hpt : ∀ T ∈ tris, T.card = 3 := by
        intro T hT; obtain ⟨O, hO, rfl⟩ := mem_image.mp hT; exact htri3 O hO
      simp only [id]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
      exact dvd_mul_left 3 tris.card
    omega
  obtain ⟨O, hOmem, hOmap⟩ := hex_fix_O
  obtain ⟨x, hxmov, rfl⟩ := mem_image.mp hOmem
  have hOcard : (orbitSet g7.1 7 x).card = 7 :=
    orbitSet_card_eq (by decide) hg7_ord1 (mem_filter.mp hxmov).2
  have hOpres : ∀ y ∈ orbitSet g7.1 7 x, g3.1 y ∈ orbitSet g7.1 7 x := by
    intro y hy; rw [← hOmap]; exact mem_map.mpr ⟨y, hy, rfl⟩
  -- Since 3 ∤ 7, g3 fixes some y ∈ orbitSet g7.1 7 x!
  obtain ⟨y, hyO, hyfix⟩ :=
    (prime_order_perm_fix_in_invariant (by decide) hg3_ord1 hOpres).1 (by rw [hOcard]; decide)
  -- Since g3 commutes with g7, g3 fixes ALL 7 points of orbitSet g7.1 7 y = orbitSet g7.1 7 x!
  have hsub : orbitSet g7.1 7 x ⊆ fixFinset g3.1 := by
    rw [← orbitSet_eq_of_mem hg7_ord1 (by decide) hyO]
    intro z hz
    obtain ⟨i, -, rfl⟩ := mem_image.mp hz
    rw [mem_fixFinset]
    have hc' : g3.1 * g7.1 ^ i = g7.1 ^ i * g3.1 := Commute.pow_right hcomm i
    have h1 := Equiv.Perm.congr_fun hc' y
    simpa [Equiv.Perm.mul_apply, hyfix] using h1
  have hle := card_le_card hsub
  omega

/-- **GLOBAL FIXED POINT THEOREM FOR `k = 16`**:
For EVERY admissible 17-colouring `c` of `J(32, 16)`, there exists a point `x : Fin 32`
fixed by EVERY automorphism in `AutColoring 16 c`! -/
theorem k16_autColoring_exists_global_fixed_point {c : KSub 32 16 → Fin 17}
    (hc : IsAdmissible 16 c) :
    ∃ x : Fin 32, ∀ g : AutColoring 16 c, g.1 x = x := by
  set G := AutColoring 16 c
  set N := Fintype.card G with hN_def
  have hmem := k16_autColoring_card_mem hc
  -- Helper for prime order N = p: G is cyclic of order p, any generator fixes ≥ 1 point
  have hprime_case : ∀ p : ℕ, Nat.Prime p → N = p →
      (∀ g : G, orderOf g.1 = p → 0 < (fixFinset g.1).card) →
      ∃ x : Fin 32, ∀ g : G, g.1 x = x := by
    intro p hp hNp hpos
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card (G := G) p (by rw [← hN_def, hNp])
    have hg1_ord : orderOf g.1 = p := by rw [Subgroup.orderOf_coe]; exact hg_ord
    obtain ⟨x, hx⟩ := card_pos.mp (hpos g hg1_ord)
    have hgx : g.1 x = x := mem_fixFinset.mp hx
    refine ⟨x, fun h => ?_⟩
    have hzpow : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _
        (by rw [Nat.card_zpowers, hg_ord, Nat.card_eq_fintype_card (α := G), ← hN_def, hNp])
    have hmem_z : h ∈ Subgroup.zpowers g := by rw [hzpow]; trivial
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem_z
    have hnat : ∀ k : ℕ, (g ^ k).1 x = x := by
      intro k; induction k with
      | zero => simp [Equiv.Perm.one_def]
      | succ k ih =>
        have : (g ^ (k + 1)).1 x = g.1 ((g ^ k).1 x) := by rw [pow_succ']; rfl
        rw [this, ih, hgx]
    cases m with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      have h1 : (g ^ (k + 1)).1 x = x := hnat (k + 1)
      rw [zpow_negSucc]
      have h3 : ((g ^ (k + 1))⁻¹).1 ((g ^ (k + 1)).1 x) = x := by
        change ((g ^ (k + 1))⁻¹ * (g ^ (k + 1))).1 x = x
        rw [inv_mul_cancel]; rfl
      rwa [h1] at h3
  -- Helper for pq-order (N = p * q with unique normal Sylow p-subgroup P_p):
  -- any x fixed by both generator g_p of P_p and an order-q element g_q is fixed by ALL of G!
  have hgen_pq : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q → N = p * q →
      ∀ g_p g_q : G, orderOf g_p = p → orderOf g_q = q →
      ∀ x : Fin 32, g_p.1 x = x → g_q.1 x = x → ∀ h : G, h.1 x = x := by
    intro p q hp hq hpq hNpq g_p g_q hordp hordq x hpx hqx h
    let H := Subgroup.closure ({g_p, g_q} : Set G)
    have hgpH : g_p ∈ H := Subgroup.subset_closure (by simp)
    have hgqH : g_q ∈ H := Subgroup.subset_closure (by simp)
    have hp_dvd : p ∣ Nat.card H := by
      have h1 : orderOf (⟨g_p, hgpH⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard _
      rwa [← Subgroup.orderOf_coe, hordp] at h1
    have hq_dvd : q ∣ Nat.card H := by
      have h1 : orderOf (⟨g_q, hgqH⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard _
      rwa [← Subgroup.orderOf_coe, hordq] at h1
    have hpq_dvd : p * q ∣ Nat.card H :=
      (Nat.coprime_primes hp hq |>.mpr hpq).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
    have hH_dvd : Nat.card H ∣ p * q := by
      rw [← hNpq, hN_def, ← Nat.card_eq_fintype_card (α := G)]
      exact Subgroup.card_subgroup_dvd_card H
    have hHtop : H = ⊤ :=
      Subgroup.eq_top_of_card_eq H (by
        rw [Nat.card_eq_fintype_card (α := G), ← hN_def, hNpq]
        exact Nat.dvd_antisymm hH_dvd hpq_dvd)
    have hhH : h ∈ H := by rw [hHtop]; trivial
    -- Stabilizer of x in G is a subgroup containing {g_p, g_q}, hence containing H = ⊤!
    let stabX : Subgroup G :=
      { carrier := {g : G | g.1 x = x}
        one_mem' := by simp [Equiv.Perm.one_def]
        mul_mem' := fun {a b} ha hb => by
          change (a * b).1 x = x
          have : (a * b).1 x = a.1 (b.1 x) := rfl
          rw [this, hb, ha]
        inv_mem' := fun {a} ha => by
          change a⁻¹.1 x = x
          have h1 : a⁻¹.1 (a.1 x) = x := by
            change (a⁻¹ * a).1 x = x; rw [inv_mul_cancel]; rfl
          rwa [ha] at h1 }
    have hHle : H ≤ stabX := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hpx
      · exact hqx
    exact hHle hhH
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h3 | h5 | h7 | h15 | h17 | h21
  · -- N = 1
    refine ⟨0, fun g => ?_⟩
    have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by change Fintype.card (AutColoring 16 c) ≤ 1; omega)
    have hg1 : g = 1 := Subsingleton.elim g 1
    rw [hg1]; rfl
  · -- N = 3
    exact hprime_case 3 (by decide) h3 (fun g hg => by rw [k16_fix_card_of_order_3 hc hg]; decide)
  · -- N = 5
    exact hprime_case 5 (by decide) h5 (fun g hg => by rw [k16_fix_card_of_order_5 hc hg]; decide)
  · -- N = 7
    exact hprime_case 7 (by decide) h7 (fun g hg => by rw [k16_fix_card_of_order_7 hc hg]; decide)
  · -- N = 15 = 5 * 3: unique normal Sylow 5-subgroup P_5, |F_5| = 2, g_3 preserves F_5 and fixes both!
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨P5⟩ := (Sylow.nonempty : Nonempty (Sylow 5 G))
    have hP5c : Nat.card P5 = 5 := by
      have hd1 : 5 ∣ Nat.card P5 := P5.dvd_card_of_dvd_card (by rw [Nat.card_eq_fintype_card, h15]; decide)
      have hd2 : Nat.card P5 ∣ 15 := by
        rw [← h15, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card P5.toSubgroup
      obtain ⟨j, hj⟩ := P5.2.exists_card_eq
      rw [hj] at hd1 hd2 ⊢
      have hle : 5 ^ j ≤ 15 := Nat.le_of_dvd (by decide) hd2
      have : j = 1 := by
        by_contra hne
        by_cases h0 : j = 0
        · rw [h0, pow_zero] at hd1; omega
        · have : 2 ≤ j := by omega
          have : 5 ^ 2 ≤ 5 ^ j := Nat.pow_le_pow_right (by decide) this
          omega
      simp [this]
    have hn5_1 : Nat.card (Sylow 5 G) = 1 := by
      have h1 := P5.card_dvd_index
      have hidx : P5.index = 3 := by
        have := Subgroup.index_mul_card P5.toSubgroup
        rw [hP5c, Nat.card_eq_fintype_card, h15] at this; omega
      rw [hidx] at h1
      have hmod := card_sylow_modEq_one 5 G
      change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hmod
      have hle := Nat.le_of_dvd (by decide) h1
      omega
    have hnormP5 : Subgroup.normalizer (P5 : Set G) = ⊤ :=
      Subgroup.index_eq_one.mp (by rw [← P5.card_eq_index_normalizer, hn5_1])
    obtain ⟨g5, hg5_ord⟩ := exists_prime_orderOf_dvd_card' (G := P5) 5 (by rw [hP5c])
    have hg5_ordG : orderOf g5.1 = 5 := by rw [Subgroup.orderOf_coe]; exact hg5_ord
    have hg5_ord1 : orderOf g5.1.1 = 5 := by rw [Subgroup.orderOf_coe]; exact hg5_ordG
    obtain ⟨g3, hg3_ord⟩ := exists_prime_orderOf_dvd_card (G := G) 3 (by rw [h15]; decide)
    have hg3_ord1 : orderOf g3.1 = 3 := by rw [Subgroup.orderOf_coe]; exact hg3_ord
    have hpres := normalizer_preserves_fixFinset (P := P5.toSubgroup) g5.2 hP5c (by decide) hg5_ordG
      (h := g3) (by change g3 ∈ Subgroup.normalizer (P5 : Set G); rw [hnormP5]; trivial)
    have hF5 : (fixFinset g5.1.1).card = 2 := k16_fix_card_of_order_5 hc hg5_ord1
    obtain ⟨x, hxF5, hxg3⟩ :=
      (prime_order_perm_fix_in_invariant (by decide) hg3_ord1 hpres).1 (by rw [hF5]; decide)
    exact ⟨x, hgen_pq 5 3 (by decide) (by decide) (by decide) h15 g5.1 g3 hg5_ordG hg3_ord x
      (mem_fixFinset.mp hxF5) hxg3⟩
  · -- N = 17
    exact hprime_case 17 (by decide) h17 (fun g hg => by rw [k16_fix_card_of_order_17 hc hg]; decide)
  · -- N = 21 = 7 * 3: unique normal Sylow 7-subgroup P_7, |F_7| = 4, g_3 preserves F_7 and 3 ∤ 4!
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨P7⟩ := (Sylow.nonempty : Nonempty (Sylow 7 G))
    have hP7c : Nat.card P7 = 7 := by
      have hd1 : 7 ∣ Nat.card P7 := P7.dvd_card_of_dvd_card (by rw [Nat.card_eq_fintype_card, h21]; decide)
      have hd2 : Nat.card P7 ∣ 21 := by
        rw [← h21, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card P7.toSubgroup
      obtain ⟨j, hj⟩ := P7.2.exists_card_eq
      rw [hj] at hd1 hd2 ⊢
      have hle : 7 ^ j ≤ 21 := Nat.le_of_dvd (by decide) hd2
      have : j = 1 := by
        by_contra hne
        by_cases h0 : j = 0
        · rw [h0, pow_zero] at hd1; omega
        · have : 2 ≤ j := by omega
          have : 7 ^ 2 ≤ 7 ^ j := Nat.pow_le_pow_right (by decide) this
          omega
      simp [this]
    have hn7_1 : Nat.card (Sylow 7 G) = 1 := by
      have h1 := P7.card_dvd_index
      have hidx : P7.index = 3 := by
        have := Subgroup.index_mul_card P7.toSubgroup
        rw [hP7c, Nat.card_eq_fintype_card, h21] at this; omega
      rw [hidx] at h1
      have hmod := card_sylow_modEq_one 7 G
      change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
      have hle := Nat.le_of_dvd (by decide) h1
      omega
    have hnormP7 : Subgroup.normalizer (P7 : Set G) = ⊤ :=
      Subgroup.index_eq_one.mp (by rw [← P7.card_eq_index_normalizer, hn7_1])
    obtain ⟨g7, hg7_ord⟩ := exists_prime_orderOf_dvd_card' (G := P7) 7 (by rw [hP7c])
    have hg7_ordG : orderOf g7.1 = 7 := by rw [Subgroup.orderOf_coe]; exact hg7_ord
    have hg7_ord1 : orderOf g7.1.1 = 7 := by rw [Subgroup.orderOf_coe]; exact hg7_ordG
    obtain ⟨g3, hg3_ord⟩ := exists_prime_orderOf_dvd_card (G := G) 3 (by rw [h21]; decide)
    have hg3_ord1 : orderOf g3.1 = 3 := by rw [Subgroup.orderOf_coe]; exact hg3_ord
    have hpres := normalizer_preserves_fixFinset (P := P7.toSubgroup) g7.2 hP7c (by decide) hg7_ordG
      (h := g3) (by change g3 ∈ Subgroup.normalizer (P7 : Set G); rw [hnormP7]; trivial)
    have hF7 : (fixFinset g7.1.1).card = 4 := k16_fix_card_of_order_7 hc hg7_ord1
    obtain ⟨x, hxF7, hxg3⟩ :=
      (prime_order_perm_fix_in_invariant (by decide) hg3_ord1 hpres).1 (by rw [hF7]; decide)
    exact ⟨x, hgen_pq 7 3 (by decide) (by decide) (by decide) h21 g7.1 g3 hg7_ordG hg3_ord x
      (mem_fixFinset.mp hxF7) hxg3⟩

end SylowNormalizerAndClassification

end Erdos835
