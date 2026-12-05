import OMAStatements.S_oeis_a076035
import Mathlib
-- Credit: @Heart-galaxy
open PowerSeries OMA.S_oeis_a076035 in
theorem OMA.solution : type_of% @OMA.S_oeis_a076035.main := by
  intro n hn
  rw [a, b, ← sub_eq_zero, ← coeff_C_mul, ← map_sub, show denominator⁻¹ - C 4 * ((1 - 3 * X * catalanGF) * denominator⁻¹) = C (-3) * (denominator * denominator⁻¹) by rw [denominator, map_neg, map_ofNat, map_ofNat]; ring, PowerSeries.mul_inv_cancel _ (by simp [denominator]), mul_one, coeff_C, if_neg (by omega)]
