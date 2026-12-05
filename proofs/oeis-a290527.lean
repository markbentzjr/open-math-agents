import OMAStatements.S_oeis_a290527
import Mathlib

/-!
# A290527: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 2*X^1 - 3*X^2 + 6*X^3 + 2*X^4 - 4*X^5`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 7` of the generating-function identity says that
`a 7 - 2 a 6 - 3 a 5 + 6 a 4 + 2 a 3 - 4 a 2 = -4`,
while the recurrence at `n = 7` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a290527 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290527.main) := by
  rintro ⟨h, -, -, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 7) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 7 (by norm_num)]
