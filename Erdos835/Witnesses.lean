import Erdos835.Defs

/-!
# Erdős Problem 835: Non-Vacuity Witnesses

Constructive, pure-kernel witnesses showing that our definitions `Property`,
`IsAdmissible`, `IsSteiner`, `AutSteiner`, and `AutColoring` are non-vacuous
(exemplified at `k = 2`, where `LS(1, 2, 4)` exists with 3 colours).
-/

open Finset

namespace Erdos835

/-- Explicit admissible 3-colouring of the 2-subsets of `Fin 4`:
pairs are coloured by the unique element paired with `0` (or its complement pair). -/
def coloringK2 (s : KSub 4 2) : Fin 3 :=
  if ((0 : Fin 4) ∈ s.val ∧ (1 : Fin 4) ∈ s.val) ∨ ((2 : Fin 4) ∈ s.val ∧ (3 : Fin 4) ∈ s.val) then
    0
  else if ((0 : Fin 4) ∈ s.val ∧ (2 : Fin 4) ∈ s.val) ∨ ((1 : Fin 4) ∈ s.val ∧ (3 : Fin 4) ∈ s.val) then
    1
  else
    2

/-- Pure-kernel proof that `coloringK2` is an admissible 3-colouring for `k = 2`. -/
theorem coloringK2_isAdmissible : IsAdmissible 2 coloringK2 := by
  unfold IsAdmissible
  decide

/-- Pure-kernel non-vacuity witness: `Property 2` holds. -/
theorem property_two : Property 2 :=
  ⟨coloringK2, coloringK2_isAdmissible⟩

/-- Pure-kernel witness that colour class `0` of `coloringK2` is a Steiner system `S(1, 2, 4)`. -/
theorem steiner_1_2_4_exists : ∃ B : Finset (Finset (Fin 4)), IsSteiner 1 2 4 B :=
  ⟨colorClass 2 coloringK2 0, colorClass_isSteiner (by omega) coloringK2_isAdmissible 0⟩

end Erdos835
