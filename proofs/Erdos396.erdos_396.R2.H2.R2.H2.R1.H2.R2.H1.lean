import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2
-- Credit: @weed1231
-- Write n = i + p c and reduce modulo p.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p i hip hin hd
  obtain ⟨c, hc⟩ := hd
  have hn : n = i + p * c := by omega
  rw [hn, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hip
