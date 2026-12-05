import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R3
-- Credit: @weed1231
-- p divides no term of the block, so every valuation in the sum is zero.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro n k p h
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  exact padicValNat.eq_zero_of_not_dvd (h i (by omega))
