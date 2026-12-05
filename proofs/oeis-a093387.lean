import OMAStatements.S_oeis_a093387
import Mathlib

open OMA.S_oeis_a093387 in
theorem OMA.solution : type_of% @OMA.S_oeis_a093387.main := by
  have e (m : ℕ) : ((2 * m).choose m : ℤ) = m.centralBinom := by rw [Nat.centralBinom_eq_two_mul_choose]
  have o (m : ℕ) : 2 * ((2 * m + 1).choose m : ℤ) = (m + 1).centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, mul_add, Nat.choose_succ_succ, Nat.choose_symm_half]
    push_cast; ring
  have r (m : ℕ) : ((m : ℤ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom :=
    mod_cast Nat.succ_mul_centralBinom_succ m
  intro n hn
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 4 ∨ n = 2 * m + 5 := ⟨(n - 4) / 2, by omega⟩ <;>
    simp [a, show ∀ k j, (2 * k + j) / 2 = k + j / 2 by omega, pow_succ]
  · linear_combination (norm := ring_nf) (-(2 * (m : ℤ) + 5)) * e (m + 2) + (2 * (m : ℤ) + 5) * o (m + 1) +
      (4 * (2 * (m : ℤ) + 2)) * e (m + 1) - (4 * (2 * (m : ℤ) + 2)) * o m
  · linear_combination (norm := (ring_nf; push_cast; ring)) (-((m : ℤ) + 3)) * o (m + 2) + (2 * (2 * (m : ℤ) + 6)) * e (m + 2) +
      (2 * (2 * (m : ℤ) + 3)) * o (m + 1) - (8 * (2 * (m : ℤ) + 3)) * e (m + 1) - r (m + 2) + 4 * r (m + 1)
