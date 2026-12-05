import OMAStatements.S_oeis_a267186
import Mathlib

/-!
# A267186: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - X^1 - X^3 + X^4`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 7` of the generating-function identity says that
`a 7 - a 6 - a 4 + a 3 = -1`,
while the recurrence at `n = 7` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a267186 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267186.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 7) h
  simp [show (1 - X) ^ 2 * (1 + X + X ^ 2) = (1 - X^1 - X^3 + X^4 : ℤ⟦X⟧) by ring, mul_add,
    mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, coeff_mul_C, ← map_ofNat (C : ℤ →+* _),
    -eq_intCast] at h
  linarith [r 7 (by norm_num)]
