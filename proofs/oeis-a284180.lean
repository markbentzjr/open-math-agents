import OMAStatements.S_oeis_a284180
import Mathlib

/-!
# A284180: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 10*X^1 - X^4 + 10*X^5`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 14` of the generating-function identity says that
`a 14 - 10 a 13 - a 10 + 10 a 9 = -10000000000`,
while the recurrence at `n = 14` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a284180 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284180.main) := by
  rintro ⟨h, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 14) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 14 (by norm_num)]
