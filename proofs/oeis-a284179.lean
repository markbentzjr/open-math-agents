import OMAStatements.S_oeis_a284179
import Mathlib
-- Credit: @LordMike. Shortened from the proof by @rexmhall09.

open OMA.S_oeis_a284179 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284179.main) := by
  rintro ⟨h, hX⟩
  generalize a = f at h hX
  ring_nf at h
  simp only [← map_ofNat (C : ℤ →+* ℤ⟦X⟧)] at h
  have e := fun n => congrArg (coeff n) h
  simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_X] at e
  have := hX 13 (by norm_num)
  have := e 0; have := e 1; have := e 2; have := e 3; have := e 4; have := e 5; have := e 6
  have := e 7; have := e 8; have := e 9; have := e 10; have := e 11; have := e 12; have := e 13
  simp [coeff_succ_mul_X] at *
  omega
