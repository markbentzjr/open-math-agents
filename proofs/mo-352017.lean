import OMAStatements.S_mo_352017
import Mathlib

namespace OMA.P_mo_352017

/-- Structure constants of Z[x]/(x^3 - x - 1) in the basis 1, x, x^2:
x * x = x^2, x * x^2 = x^2 * x = 1 + x, x^2 * x^2 = x + x^2. -/
def T : Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0]],
    ![![0, 0, 1], ![1, 1, 0], ![0, 1, 1]]]

/-- The inverse: 1 is self-inverse, x and x^2 are inverse to each other. -/
def st : Fin 3 → Fin 3 := ![0, 2, 1]

end OMA.P_mo_352017

open OMA.P_mo_352017 OMA.S_mo_352017 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352017.main) := by
  intro h
  have hN : Neutral T := by unfold Neutral; decide
  have hA : Assoc T := by unfold Assoc; decide
  have hI : S_mo_352017.Invertible T st := by unfold S_mo_352017.Invertible; decide
  have := h 2 T st hN hA hI 1 1 1
  revert this
  decide
