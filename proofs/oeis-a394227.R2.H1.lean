import OMAReductions.R_oeis_a394227_R2

theorem OMA.solution : OMA.R_oeis_a394227_R2.H1 := by
  intro m hm
  refine ⟨223332222263233222262232626322222222336226232236222262323326222336, lt_of_le_of_lt hm (by decide +kernel), ?_⟩
  unfold OMA.S_oeis_a394227.T
  decide +kernel
