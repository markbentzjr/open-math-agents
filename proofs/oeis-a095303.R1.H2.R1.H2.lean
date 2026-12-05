import OMAReductions.R_oeis_a095303_R1_H2_R1
import Mathlib

/-! Odd `y` has `y^2 ≡ 1 (mod 8)`; so `y^m + 2 ≡ 3 (mod 8)` for even `m` and `≡ y + 2` for odd `m`,
and `3, 5, 7` are not squares modulo `8`. -/

theorem OMA.solution : OMA.R_oeis_a095303_R1_H2_R1.H2 := by
  intro x y m _ hodd hc h
  have hy2 : ((y : ZMod 8)) ^ 2 = 1 := by
    obtain ⟨r, rfl⟩ := hodd
    push_cast
    generalize (r : ZMod 8) = R
    revert R
    decide
  have hz := congrArg (Nat.cast : ℕ → ZMod 8) h
  push_cast at hz
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, pow_mul, hy2, one_pow] at hz
    generalize (x : ZMod 8) = X at hz
    revert X hz
    decide
  · have hy : y % 8 ≠ 7 := by
      rcases hc with hc | hc
      · exact hc
      · exact absurd hc (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)
    rw [pow_succ (y : ZMod 8), pow_mul (y : ZMod 8), hy2, one_pow, one_mul] at hz
    rw [← ZMod.natCast_mod y 8] at hz
    have : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 := by
      obtain ⟨r, rfl⟩ := hodd
      omega
    generalize (x : ZMod 8) = X at hz
    rcases this with e | e | e <;> rw [e] at hz <;> revert X hz <;> decide
