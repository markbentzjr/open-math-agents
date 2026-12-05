import OMAStatements.S_oeis_a287192
import Mathlib

/-!
# A287192: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 5*X^2 + 4*X^4`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 6` of the generating-function identity says that
`a 6 - 5 a 4 + 4 a 2 = -12`,
while the recurrence at `n = 6` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a287192 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287192.main) := by
  rintro ⟨h, -, -, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 6) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 6 (by norm_num)]
