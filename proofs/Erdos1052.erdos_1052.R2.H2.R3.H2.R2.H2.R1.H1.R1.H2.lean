import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1
-- Credit: @DPS0340
-- The prime factorization of a positive integer multiplies back to it (Nat.factorization_prod_pow_eq_self).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro n hn
  have h := Nat.factorization_prod_pow_eq_self hn.ne'
  rw [Finsupp.prod] at h
  simpa [Nat.support_factorization] using h
