import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro avoid
    by_contra! hsmall
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have hne : m.minFac ≠ 2 := by
      intro heq
      exact hodd (heq ▸ Nat.minFac_dvd m)
    exact avoid m.minFac hp hne hsmall (Nat.minFac_dvd m)
  · intro hD r hr hne hrD hd
    have hmin : m.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hd
    omega
