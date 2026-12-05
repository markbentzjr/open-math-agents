import OMAStatements.S_oeis_a378419

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a378419.main := by
  intro n hn
  have hnot : n ∉ Finset.Icc 1 21 := by
    simp only [Finset.mem_Icc]
    omega
  simp [OMA.S_oeis_a378419.a, hnot]
