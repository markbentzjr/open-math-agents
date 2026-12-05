import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R4
-- Credit: @jhkchan
-- H1 := ∀ n p j : ℕ, 0 < p → 2 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ^ 2 ≤ 2 * n

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H1 := by
-- If 2 * n < p ^ 2 ≤ p ^ j then (2 * n) / p ^ j = 0, and nothing is below 0.
  intro n p j hp hj h
  by_contra hc
  have h1 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp hj
  have h2 : 2 * n / p ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_of_not_le hc) h1)
  rw [h2] at h
  exact absurd h (Nat.not_lt_zero _)

