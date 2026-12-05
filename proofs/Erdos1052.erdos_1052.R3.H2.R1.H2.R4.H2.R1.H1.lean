import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R1.H1
-- Credit: @weed1231
-- Reuses weed1231's canonical prime-power product bound from PR 65369 on a distinct parent.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1.H1 := by
  intro n B hn hparts
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn.ne'
    _ ≤ ∏ _p ∈ n.primeFactors, B :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hparts p hp)
    _ = B ^ n.primeFactors.card := by simp
