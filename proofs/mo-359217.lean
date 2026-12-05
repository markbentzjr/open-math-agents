import OMAStatements.S_mo_359217
import Mathlib

/-!
The formula already fails at `q = 3`, as a comment on the question points out. There `P = 6`,
and the `n` with `n^2 + 1 ≤ 6` are `0, 1, 2`; of these `n = 1` gives `n^2 + 1 = 2`, which is not
coprime to `6`, so `N(3) = 2`. The formula gives `3`. The counting argument ignores the
constraint `n^2 + 1 ≤ P` (it counts residues modulo `P`).
-/

namespace OMA.P359217

open OMA.S_mo_359217

lemma prim3 : primorial 3 = 6 := by
  unfold primorial
  decide

lemma N3 : N 3 = 2 := by
  unfold N
  rw [prim3]
  decide

lemma formula3 : formula 3 = 3 := by
  unfold formula
  decide

end OMA.P359217

open OMA.P359217 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359217.main) := by
  intro h
  have := h 3 Nat.prime_three
  rw [N3, formula3] at this
  exact absurd this (by decide)
