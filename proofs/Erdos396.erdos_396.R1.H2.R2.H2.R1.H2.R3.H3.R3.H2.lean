import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R3
-- Updated for the rewritten parent statement.

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3.H2 := by
  intro n p hp _ j hj
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt hj)
