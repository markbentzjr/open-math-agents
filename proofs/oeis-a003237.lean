import OMAStatements.S_oeis_a003237

/-! Credit: @unserus

Disproof: the conjectured identity fails at x^12. With a(8) = 19, a(11) = 110, a(12) = 204 and
a(13) = 366 (computed from the definition), the coefficient of x^12 on the left is
a(13) - a(12) - 2 a(11) + 3 a(8) = -1, while the right side has degree 6. -/

namespace OMAA003237Helpers
open OMA.S_oeis_a003237

theorem v8 : a 8 = 19 := by decide
theorem v11 : a 11 = 110 := by decide
theorem v12 : a 12 = 204 := by decide
theorem v13 : a 13 = 366 := by decide

end OMAA003237Helpers

open OMAA003237Helpers OMA.S_oeis_a003237 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003237.main) := by
  intro h
  have h12 := congrArg (coeff 12) h
  have hL : ((mk fun n => (a (n + 1) : ℤ)) * (1 - X - 2 * X ^ 2 + 3 * X ^ 5)) =
      (mk fun n => (a (n + 1) : ℤ)) - X ^ 1 * (mk fun n => (a (n + 1) : ℤ))
        - C (2 : ℤ) * (X ^ 2 * (mk fun n => (a (n + 1) : ℤ)))
        + C (3 : ℤ) * (X ^ 5 * (mk fun n => (a (n + 1) : ℤ))) := by
    simp only [map_ofNat]; ring
  have hR : (X * (1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5) : PowerSeries ℤ) =
      X ^ 1 - X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6 := by ring
  rw [hL, hR] at h12
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at h12
  norm_num [v8, v11, v12, v13] at h12
