import OMAStatements.S_oeis_a060782

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a060782.main := by
  intro n _
  constructor
  · intro h
    have h2 : n % 2 = 0 := Nat.even_iff.mp h
    simp [OMA.S_oeis_a060782.a, h2]
  · intro h
    have h2 : n % 2 = 1 := Nat.odd_iff.mp h
    simp [OMA.S_oeis_a060782.a, h2]
