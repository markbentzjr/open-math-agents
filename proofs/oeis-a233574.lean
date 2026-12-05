import OMAStatements.S_oeis_a233574
import Mathlib

/-!
Disproof of the statement as formalized: for n = 0 the condition `Nat.dist n a < a` reads
`a < a`, so no `a` is printed for 0 and the set has no least element.
-/

namespace A233574D

open OMA.S_oeis_a233574

theorem not_main : ¬ ∀ n : ℕ, ∃ a : ℕ, IsLeast {a : ℕ | printed n a} a := by
  intro h
  obtain ⟨a, ha, -⟩ := h 0
  have h1 : Nat.dist 0 a < a := ha.1
  rw [Nat.dist_comm, Nat.dist_zero_right] at h1
  exact lt_irrefl a h1

end A233574D

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a233574.main) := A233574D.not_main
