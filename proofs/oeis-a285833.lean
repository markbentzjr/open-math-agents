import OMAStatements.S_oeis_a285833
import Mathlib

/-!
# A285833: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 111*X^2 + 1110*X^4 - 1000*X^6`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 12` of the generating-function identity says that
`a 12 - 111 a 10 + 1110 a 8 - 1000 a 6 = 100000000`,
while the recurrence at `n = 12` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a285833 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285833.main) := by
  rintro ⟨h, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 12) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 12 (by norm_num)]
