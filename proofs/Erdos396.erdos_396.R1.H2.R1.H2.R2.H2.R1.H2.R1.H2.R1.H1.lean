import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @weed1231
-- x = p * (x / p), so p ^ 2 ≤ 2 * x is p * p ≤ p * (2 * (x / p)); cancel p > 0.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p hp hd
  have hx : 2 * x = p * (2 * (x / p)) := by
    rw [Nat.mul_left_comm, Nat.mul_div_cancel' hd]
  rw [hx, pow_two]
  exact (Nat.mul_le_mul_left_iff hp).symm
