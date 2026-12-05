import OMAStatements.S_oeis_a266532

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a266532.main := by
  intro n hn hn52
  interval_cases n <;> rfl
