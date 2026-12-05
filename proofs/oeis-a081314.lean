import OMAStatements.S_oeis_a081314

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a081314.main := by
  intro n hn
  exact ⟨OMA.S_oeis_a081314.a n, rfl⟩
