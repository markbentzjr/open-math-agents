import OMAReductions.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1

-- Step wpc-barendregt-geuvers-klop.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction wpc-barendregt-geuvers-klop.R1.H2.R1.H3.R1.H2.R1
-- Credit: @Stackcalw
-- Reduction by @my-other-github-account (PR 53613).

theorem OMA.solution : OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨I, s, a, d, e, n, q, h1, h2, h3, h4, h5, h6⟩
  have step : ∀ i, a i → e i := fun i ha => h3 i ha ((h2 i).mpr (h1 i ha))
  have hq : q := h4 (fun i hd => step (s i) ((h2 i).mp hd))
  exact h6 (step n h5) hq
-- (check re-run after the reduction merged)
