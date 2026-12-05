import OMAStatements.S_oeis_a292177
import Mathlib

open OMA.S_oeis_a292177

theorem OMA.solution : type_of% @OMA.S_oeis_a292177.main := by
  intro p hp hodd
  have h3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega
  unfold coefficient
  rw [Nat.Prime.divisors hp, Finset.sum_pair (show (1 : ℕ) ≠ p by omega), Nat.div_one, Nat.div_self hp.pos]
  unfold positiveCoefficient negativeCoefficient
  have e1 : (0 : ℕ).choose (p - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [e1, show ¬ p - 1 ≤ 1 by omega, show ¬ (2 ≤ 1) by omega]
