import OMAStatements.S_oeis_a299272
import Mathlib

/-!
# A299272: Barker's g.f. and recurrence follow from the generating function

The statement defines `a n` as the coefficient of `x^n` of `N / D` with `D = (1 - x^3)^3`. Then
`(∑ a n x^n) * D = N`. The first claim is this identity with `D` written as
`(1 - x)^3 (1 + x + x^2)^3`. For the second, compare the coefficients of `x^n` for `n > 9`:
`D = 1 - 3 x^3 + 3 x^6 - x^9` and `N` has degree `9`.
-/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a299272.main := by
  have hD : constantCoeff ((1 - X ^ 3) ^ 3 : ℚ⟦X⟧) ≠ 0 := by simp
  have hmk : PowerSeries.mk OMA.S_oeis_a299272.a = ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : ℚ⟦X⟧) *
      ((1 - X ^ 3) ^ 3)⁻¹ := by
    ext n
    simp [OMA.S_oeis_a299272.a]
  have h1 : PowerSeries.mk OMA.S_oeis_a299272.a * ((1 - X ^ 3) ^ 3 : ℚ⟦X⟧) =
      (X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 := by
    rw [hmk, mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
  refine ⟨?_, ?_⟩
  · have e : ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 3 : ℚ⟦X⟧) = (1 - X ^ 3) ^ 3 := by ring
    rw [e, h1]
    ring
  · intro n hn
    have e3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have e6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
    have e18 : (18 : ℚ⟦X⟧) = C (18 : ℚ) := (map_ofNat C 18).symm
    have e34 : (34 : ℚ⟦X⟧) = C (34 : ℚ) := (map_ofNat C 34).symm
    have e45 : (45 : ℚ⟦X⟧) = C (45 : ℚ) := (map_ofNat C 45).symm
    have eL : PowerSeries.mk OMA.S_oeis_a299272.a * ((1 - X ^ 3) ^ 3 : ℚ⟦X⟧) =
        PowerSeries.mk OMA.S_oeis_a299272.a - C (3 : ℚ) * (PowerSeries.mk OMA.S_oeis_a299272.a * X ^ 3)
          + C (3 : ℚ) * (PowerSeries.mk OMA.S_oeis_a299272.a * X ^ 6) - PowerSeries.mk OMA.S_oeis_a299272.a * X ^ 9 := by
      rw [← e3]
      ring
    have eN : ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : ℚ⟦X⟧) =
        1 + C (6 : ℚ) * X ^ 1 + C (18 : ℚ) * X ^ 2 + C (34 : ℚ) * X ^ 3 + C (45 : ℚ) * X ^ 4 + C (45 : ℚ) * X ^ 5 + C (34 : ℚ) * X ^ 6 + C (18 : ℚ) * X ^ 7 + C (6 : ℚ) * X ^ 8 + X ^ 9 := by
      rw [← e6, ← e18, ← e34, ← e45]
      ring
    have h2 := congrArg (coeff n) h1
    rw [eL, eN] at h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have t3 : 3 ≤ m + 10 := by omega
    have t6 : 6 ≤ m + 10 := by omega
    have t9 : 9 ≤ m + 10 := by omega
    have z0 : ¬ (m + 10 = 0) := by omega
    have u1 : 1 ≤ m + 10 := by omega
    have z1 : ¬ (m + 10 - 1 = 0) := by omega
    have u2 : 2 ≤ m + 10 := by omega
    have z2 : ¬ (m + 10 - 2 = 0) := by omega
    have u3 : 3 ≤ m + 10 := by omega
    have z3 : ¬ (m + 10 - 3 = 0) := by omega
    have u4 : 4 ≤ m + 10 := by omega
    have z4 : ¬ (m + 10 - 4 = 0) := by omega
    have u5 : 5 ≤ m + 10 := by omega
    have z5 : ¬ (m + 10 - 5 = 0) := by omega
    have u6 : 6 ≤ m + 10 := by omega
    have z6 : ¬ (m + 10 - 6 = 0) := by omega
    have u7 : 7 ≤ m + 10 := by omega
    have z7 : ¬ (m + 10 - 7 = 0) := by omega
    have u8 : 8 ≤ m + 10 := by omega
    have z8 : ¬ (m + 10 - 8 = 0) := by omega
    have z9 : ¬ (m + 10 = 9) := by omega
    simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_mul_X_pow', coeff_one, coeff_X_pow, coeff_C,
      t3, t6, t9, z0, u1, z1, u2, z2, u3, z3, u4, z4, u5, z5, u6, z6, u7, z7, u8, z8, z9, if_true, if_false] at h2
    linear_combination h2
