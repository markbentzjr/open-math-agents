import OMAStatements.S_oeis_a394511

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a394511.main := by
  intro n hn
  unfold OMA.S_oeis_a394511.a
  rw [if_neg (by omega : n ≠ 1), if_neg (by omega : ¬ n ≤ 5)]
  omega
