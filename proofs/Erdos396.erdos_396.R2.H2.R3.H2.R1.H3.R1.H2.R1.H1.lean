import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1
-- Credit: @weed1231
-- p ^ (j + 1) = p * p ^ j. If p ^ j ≤ 2 r then p * p ^ j ≤ 2 p r. If 2 r < p ^ j then
-- p * p ^ j ≥ 2 p r + p > 2 p r + 2 i.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1.H1 := by
  intro p r i j hi
  rw [pow_succ']
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h2 : p * (2 * r + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p hc
    have e : p * (2 * r + 1) = 2 * (p * r) + p := by ring
    omega
  · intro h
    have h2 : p * p ^ j ≤ p * (2 * r) := Nat.mul_le_mul_left p h
    have e : p * (2 * r) = 2 * (p * r) := by ring
    omega
