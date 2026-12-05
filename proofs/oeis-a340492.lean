import OMAStatements.S_oeis_a340492

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a340492.main := by
  intro n _
  unfold OMA.S_oeis_a340492.a
  rfl
