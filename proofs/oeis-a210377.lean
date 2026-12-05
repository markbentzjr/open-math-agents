import OMAStatements.S_oeis_a210377
import Mathlib

open OMA.S_oeis_a210377 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210377.main) := by
  intro ⟨h, _, k⟩
  generalize a = f at *
  apply_fun coeff 7 at h
  simp [← map_ofNat C, -eq_intCast, show (1-X:ℤ⟦X⟧)^4=1-4*X+6*X^2-4*X^3+X^4 by ring, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', k] at h
  linarith
