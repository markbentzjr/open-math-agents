import OMAStatements.S_mo_27217

-- Problem: Multidigraphs with the degree profile of a symmetric binary operation
-- (MathOverflow 27217)
-- Upstream: statements/mo-27217.lean (declaration OMA.S_mo_27217.main)
-- Credit: @marcusbuffett
-- Counterexample with n = 2 and no loops or repeated arrows: object nodes 0, 1 and argument
-- nodes 2, 3, 4, with arrows 0 to 1, 0 to 2, 0 to 3, 1 to 2, 1 to 3, 1 to 4, 2 to 4, 3 to 0 and
-- 4 to 1. Objects have 3 out-arrows, arguments have 2 in-arrows and 1 out-arrow, but the
-- arrow from 0 to 1 joins two object nodes. (The MathOverflow answer gives an n = 1 example
-- with loops.)

namespace OMA.P27217

/-- The arrows of the counterexample. -/
def E (u v : Fin 5) : ℕ :=
  match u.val, v.val with
  | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
  | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1
  | 2, 4 => 1 | 3, 0 => 1 | 4, 1 => 1
  | _, _ => 0

/-- The object nodes. -/
def O : Finset (Fin 5) := {0, 1}

theorem obj : ∀ v ∈ O, ∑ w, E v w = 2 + 1 := by decide

theorem arg : ∀ v ∉ O, ∑ u, E u v = 2 ∧ ∑ w, E v w = 1 := by decide

end OMA.P27217

open OMA.P27217 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27217.main) := by
  intro h
  have := h 2 E O (by decide) obj arg 0 1 (by decide)
  exact absurd this (by decide)
