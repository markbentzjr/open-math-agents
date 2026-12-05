import OMAStatements.S_oeis_a112823

theorem OMA.solution : type_of% @OMA.S_oeis_a112823.main := by
  intro h N hN hEven
  obtain ⟨n, rfl⟩ := hEven
  obtain ⟨p, hp⟩ := h n (by omega)
  obtain ⟨_, hprime, q, hq, hsum⟩ := hp.1
  exact ⟨p, q, hprime, hq, by omega⟩
