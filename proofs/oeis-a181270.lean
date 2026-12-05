import OMAStatements.S_oeis_a181270
import Mathlib

/-!
Proof. `G`: the transfer step of `afterFirst` satisfies M^4 = 4 M^3 + 4 M^2 - 16 M identically
(unfold four steps and compare coefficients). `H`: the defect of the same recurrence for
`beforeFirst` at k + 1 is the sum of the defects at k for p and !p plus the defect of
`afterFirst`, so it vanishes by induction. The lag identity is `H` for n >= 5 and a computation
below.
-/

open OMA.S_oeis_a181270

theorem G (k : ℕ) (a b c : Bool) : afterFirst (k + 4) a b c =
    4 * afterFirst (k + 3) a b c + 4 * afterFirst (k + 2) a b c - 16 * afterFirst (k + 1) a b c := by
  simp only [afterFirst, Bool.not_not]
  ring

theorem H (k : ℕ) : ∀ p, beforeFirst (k + 5) p =
    4 * beforeFirst (k + 4) p + 4 * beforeFirst (k + 3) p - 16 * beforeFirst (k + 2) p := by
  induction k with
  | zero => decide
  | succ k ih =>
    intro p
    have t j : beforeFirst (j + 1) p =
      beforeFirst j p + afterFirst j p p (!p) + beforeFirst j (!p) := rfl
    linear_combination t (k + 5) - 4 * t (k + 4) - 4 * t (k + 3) + 16 * t (k + 2) + ih p +
      ih (!p) + G (k + 1) p p (!p)

theorem OMA.solution : type_of% @OMA.S_oeis_a181270.main := by
  refine ⟨fun n => ?_, fun k => H k false⟩
  rcases lt_or_ge n 5 with h | h
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := H k false
    simp [lag, numerator, OMA.S_oeis_a181270.sequence]
    linarith
