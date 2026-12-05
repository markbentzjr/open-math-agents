import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R1
-- Credit: @weed1231
-- Write n = i + p * c; then n % p = i % p = i.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1.H1 := by
  intro n p i hip hin hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hn : n = i + p * c := by omega
  rw [hn, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hip
