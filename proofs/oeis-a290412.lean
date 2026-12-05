import OMAStatements.S_oeis_a290412
import Mathlib

/-!
# A290412: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 10*X^1 - 11*X^2 + 110*X^3 + 10*X^4 - 100*X^5`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 9` of the generating-function identity says that
`a 9 - 10 a 8 - 11 a 7 + 110 a 6 + 10 a 5 - 100 a 4 = -100`,
while the recurrence at `n = 9` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a290412 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290412.main) := by
  rintro ⟨h, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 9) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 9 (by norm_num)]
