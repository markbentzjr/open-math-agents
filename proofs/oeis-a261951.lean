import OMAStatements.S_oeis_a261951

open OMA.S_oeis_a261951 PowerSeries

private theorem inc_period (n : ℕ) : inc (n + 8) = inc n := by
  unfold inc
  rw [show (n + 8) % 2 = n % 2 by omega, show (n + 8) % 8 = n % 8 by omega]

private theorem recurrence (n : ℕ) (h : 10 < n) :
    (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 11 ≤ n by omega)
  have high : a (k + 8 + 3) = a (k + 8 + 1) + inc (k + 8 + 3) := rfl
  have low : a (k + 3) = a (k + 1) + inc (k + 3) := rfl
  rw [show 11 + k = k + 8 + 3 by omega,
    show k + 8 + 3 - 2 = k + 8 + 1 by omega,
    show k + 8 + 3 - 8 = k + 3 by omega,
    show k + 8 + 3 - 10 = k + 1 by omega, high, low]
  push_cast
  rw [show k + 8 + 3 = k + 3 + 8 by omega, inc_period]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a261951.main := by
  refine ⟨recurrence, ?_⟩
  rw [show ((X : PowerSeries ℤ) - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) =
      1 - X ^ 2 - X ^ 8 + X ^ 10 by ring]
  rw [mul_add, mul_sub, mul_sub, mul_one]
  rw [show (3 : PowerSeries ℤ) * X = 3 * X ^ 1 by rw [pow_one]]
  rw [show (7 : PowerSeries ℤ) = C (7 : ℤ) by simp,
    show (3 : PowerSeries ℤ) = C (3 : ℤ) by simp,
    show (14 : PowerSeries ℤ) = C (14 : ℤ) by simp,
    show (15 : PowerSeries ℤ) = C (15 : ℤ) by simp,
    show (12 : PowerSeries ℤ) = C (12 : ℤ) by simp,
    show (9 : PowerSeries ℤ) = C (9 : ℤ) by simp,
    show (8 : PowerSeries ℤ) = C (8 : ℤ) by simp]
  ext n
  simp only [map_add, map_sub, coeff_C, coeff_one, coeff_mul_X_pow', coeff_mk]
  by_cases h : 10 < n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 8 ≤ n by omega),
      if_pos (show 10 ≤ n by omega)]
    simp (disch := omega) only [if_pos, if_neg, add_zero]
    linarith [recurrence n h]
  · interval_cases n <;> norm_num [a, inc]