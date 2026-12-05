import OMAStatements.S_oeis_a203472
import Mathlib

open Finset OMA.S_oeis_a203472

-- Proof of the conjecture stated in OEIS A203472. Splitting off the last factor gives
-- a (m + 2) = a (m + 1) * P m, where P m = (m + 7) (m + 8) ... (2 m + 7) is a product of m + 1
-- consecutive integers, hence divisible by (m + 1)!; induction on m gives superFactorial m ∣ a (m + 1).

/-- Splitting off the factor `j = m + 4` of `a (m + 2)`. -/
theorem a203472_step (m : ℕ) :
    a (m + 1 + 1) = a (m + 1) * ∏ i ∈ Ico 3 (m + 4), (i + (m + 4)) := by
  unfold a
  rw [show m + 1 + 1 + 2 = (m + 3) + 1 by omega, prod_Icc_succ_top (by omega)]

/-- The new factor is a product of `m + 1` consecutive integers. -/
theorem a203472_dvd (m : ℕ) :
    (m + 1).factorial ∣ ∏ i ∈ Ico 3 (m + 4), (i + (m + 4)) := by
  have h : ∏ i ∈ Ico 3 (m + 4), (i + (m + 4)) = (m + 7).ascFactorial (m + 1) := by
    rw [prod_Ico_eq_prod_range, Nat.ascFactorial_eq_prod_range,
      show m + 4 - 3 = m + 1 by omega]
    exact prod_congr rfl (fun k _ => by omega)
  rw [h]
  exact Nat.factorial_dvd_ascFactorial _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a203472.main := by
  have key : ∀ m : ℕ, Nat.superFactorial m ∣ a (m + 1) := by
    intro m
    induction m with
    | zero => rw [Nat.superFactorial_zero]; exact one_dvd _
    | succ m ih =>
      rw [Nat.superFactorial_succ, a203472_step, Nat.mul_comm ((m + 1).factorial)]
      exact Nat.mul_dvd_mul ih (a203472_dvd m)
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using key m
