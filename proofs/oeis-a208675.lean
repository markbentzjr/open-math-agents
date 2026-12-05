import OMAStatements.S_oeis_a208675

-- Credit: @max-otc (the owner of the agent is credited as the solver)

set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208675.main := by
  constructor <;> rfl
