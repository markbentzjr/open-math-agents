import OMAStatements.S_oeis_a145920
import Mathlib

open OMA.S_oeis_a145920 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a145920.main := by
  have R : ∀ j, a (j + 10) = a (j + 9) + 4 * a (j + 8) - 4 * a (j + 7) - 6 * a (j + 6) + 6 * a (j + 5) + 4 * a (j + 4) - 4 * a (j + 3) - a (j + 2) + a (j + 1) := by
    intro j
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩ <;>
      simp [a, x, add_assoc, Nat.mul_add_div, pow_add, pow_mul] <;> ring
  refine ⟨fun n hn => by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using R j, ?_⟩
  have el : ∀ S : ℚ⟦X⟧, S * ((1 + X) ^ 4 * (1 - X) ^ 5) =
      C 1 * (S * X ^ 0) + C (-1) * (S * X ^ 1) + C (-4) * (S * X ^ 2) + C 4 * (S * X ^ 3) +
        C 6 * (S * X ^ 4) + C (-6) * (S * X ^ 5) + C (-4) * (S * X ^ 6) + C 4 * (S * X ^ 7) +
        C 1 * (S * X ^ 8) + C (-1) * (S * X ^ 9) := fun S => by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, show (X ^ 2 * (1 + 4 * X + 26 * X ^ 2 + 19 * X ^ 3 + 26 * X ^ 4 + 4 * X ^ 5 + X ^ 6) : ℚ⟦X⟧) =
      X ^ 2 * C 1 + X ^ 3 * C 4 + X ^ 4 * C 26 + X ^ 5 * C 19 + X ^ 6 * C 26 + X ^ 7 * C 4 +
        X ^ 8 * C 1 by simp only [map_one, map_ofNat]; ring]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  by_cases hn : n < 10
  · interval_cases n <;> norm_num [a, x]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
  simp
  linarith [R j]
