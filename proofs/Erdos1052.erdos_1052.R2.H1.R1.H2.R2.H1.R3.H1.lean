import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3.H1
-- Credit: @josephcsoti

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3.H1 := by
  intro p e
  exact (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right (p ^ e))).symm
