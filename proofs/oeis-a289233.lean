import OMAStatements.S_oeis_a289233

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a289233.main := by
  intro n
  change (n * (n + 1) - ((n + 3) % 12) / 6) / 6 =
    (n * (n + 1) - ((n + 3) % 12) / 6) / 6
  rfl
