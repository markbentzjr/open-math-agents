import OMAStatements.S_oeis_a072216

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a072216.main := by
  intro n hn
  simp [OMA.S_oeis_a072216.a]
  interval_cases n <;> rfl
