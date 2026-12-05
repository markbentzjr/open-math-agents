import OMAStatements.S_oeis_a322599

-- Problem: A322599, Barker's g.f. and recurrence from the closed form of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write m = 12 q + r. For each residue r, every term a(m + k) of the recurrence is a cubic
polynomial in q (the brackets are fixed by r), and the combination is identically 0. The g.f.
denominator expands to 1 - x - x^2 + 2x^5 - x^8 - x^9 + x^10, so the coefficients of the product
vanish from x^10 on by the recurrence, and the first 10 are checked from the values a(0..9). -/

namespace OMA_A322599_Proof

open OMA.S_oeis_a322599 PowerSeries

theorem mod2 (q c : ℕ) : (12 * q + c) % 2 = c % 2 := by omega

theorem mod12 (q c : ℕ) : (12 * q + c) % 12 = c % 12 := by omega

theorem v0 : a 0 = 0 := by norm_num [a, c2]
theorem v1 : a 1 = 1 := by norm_num [a, c2]
theorem v2 : a 2 = 4 := by norm_num [a, c2]
theorem v3 : a 3 = 13 := by norm_num [a, c2]
theorem v4 : a 4 = 34 := by norm_num [a, c2]
theorem v5 : a 5 = 68 := by norm_num [a, c2]
theorem v6 : a 6 = 121 := by norm_num [a, c2]
theorem v7 : a 7 = 197 := by norm_num [a, c2]
theorem v8 : a 8 = 299 := by norm_num [a, c2]
theorem v9 : a 9 = 432 := by norm_num [a, c2]

theorem recD (m : ℕ) : (1 : ℚ) * a (m + 10) + (-1 : ℚ) * a (m + 9) + (-1 : ℚ) * a (m + 8) + (2 : ℚ) * a (m + 5) + (-1 : ℚ) * a (m + 2) + (-1 : ℚ) * a (m + 1) + (1 : ℚ) * a (m) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ m = 12 * q + r :=
    ⟨m / 12, m % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 12).symm⟩
  interval_cases r <;> simp only [a, c2, Nat.add_assoc, mod2, mod12] <;> norm_num <;> ring

theorem gf : PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) = (X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 + 7 * X ^ 7 + 3 * X ^ 8) : PowerSeries ℚ) := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) = C (1 : ℚ) * (S * X ^ 0) + C (-1 : ℚ) * (S * X ^ 1) + C (-1 : ℚ) * (S * X ^ 2) + C (2 : ℚ) * (S * X ^ 5) + C (-1 : ℚ) * (S * X ^ 8) + C (-1 : ℚ) * (S * X ^ 9) + C (1 : ℚ) * (S * X ^ 10) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 + 7 * X ^ 7 + 3 * X ^ 8) : PowerSeries ℚ) = (X ^ 1 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 2 : PowerSeries ℚ) * C (3 : ℚ) + (X ^ 3 : PowerSeries ℚ) * C (8 : ℚ) + (X ^ 4 : PowerSeries ℚ) * C (17 : ℚ) + (X ^ 5 : PowerSeries ℚ) * C (21 : ℚ) + (X ^ 6 : PowerSeries ℚ) * C (21 : ℚ) + (X ^ 7 : PowerSeries ℚ) * C (16 : ℚ) + (X ^ 8 : PowerSeries ℚ) * C (7 : ℚ) + (X ^ 9 : PowerSeries ℚ) * C (3 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A322599_Proof

open OMA.S_oeis_a322599 OMA_A322599_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a322599.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  rw [show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega,
    show m + 11 - 5 = m + 6 by omega, show m + 11 - 8 = m + 3 by omega,
    show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
  have h := recD (m + 1)
  simp at h
  linarith
