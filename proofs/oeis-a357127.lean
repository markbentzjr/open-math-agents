import OMAStatements.S_oeis_a357127
import Mathlib.Tactic.Simproc.Factors

/-! Shorter disproof: `a 35 = a 61 = 97` (the greatest prime factors of `35^3 - 1` and `61^3 - 1`,
computed by the `Nat.primeFactorsList` simproc), but `gcd(35^2+35+1, 61^2+61+1) = 1261 ≠ 97`. -/

open OMA.S_oeis_a357127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main) := fun h => by
  have e35 : a 35 = 97 := by simp [a, A081257, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
  have e61 : a 61 = 97 := by simp [a, A081257, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
  have := (h.2 35 61 (by norm_num) (by norm_num) (by norm_num) (by rw [e35, e61])).1
  rw [e35] at this
  norm_num at this
