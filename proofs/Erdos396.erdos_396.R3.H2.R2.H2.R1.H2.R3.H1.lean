import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3
-- Credit: @weed1231
-- Mathlib: padicValNat.eq_zero_of_not_dvd.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro p m _ hd
  exact padicValNat.eq_zero_of_not_dvd hd
