import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib
-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p i hip hin hdvd hp2
  obtain ⟨c, hc⟩ := hdvd
  have hn : n = p * c + i := by omega
  have hmod : n % p = i := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
  rw [pow_one, hmod]
  exact hp2
