import OMAStatements.S_oeis_a283713
import Mathlib

/-!
# A283713: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 10*X^1 - X^4 + 10*X^5`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 8` of the generating-function identity says that
`a 8 - 10 a 7 - a 4 + 10 a 3 = 11000`,
while the recurrence at `n = 8` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a283713 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283713.main) := by
  rintro ⟨h, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 8) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 8 (by norm_num)]
