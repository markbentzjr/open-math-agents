import OMAStatements.S_oeis_a267183

open OMA.S_oeis_a267183 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267183.main := by
  have shift (n : ℕ) (hn : 0 < n) : a (n + 3) = a n + 1 := by
    rw [a, T, dif_neg (by omega), dif_neg (by omega), Nat.add_sub_cancel]
    rfl
  have recur (n : ℕ) (hn : 4 < n) : (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
    have h1 := shift (n - 3) (by omega)
    have h2 := shift (n - 4) (by omega)
    rw [show n - 3 + 3 = n by omega] at h1
    rw [show n - 4 + 3 = n - 1 by omega] at h2
    omega
  refine ⟨recur, ?_⟩
  -- After expanding the denominator, the coefficient identity is the recurrence.
  rw [show ((1 - X) ^ 2 * (1 + X + X ^ 2) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 3 + X ^ 4 by ring,
    mul_add, mul_sub, mul_sub, mul_one]
  ext n
  simp only [map_add, map_sub, coeff_mk, coeff_mul_X_pow', ← map_ofNat (C : ℤ →+* ℤ⟦X⟧),
    coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_one]
  by_cases hn : 4 < n
  · have h := recur n hn
    split_ifs <;> omega
  · interval_cases n <;> simp [a, T]
