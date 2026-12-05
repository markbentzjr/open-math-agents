import OMAStatements.S_oeis_a134546

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a134546.main) := by
  intro h
  obtain ⟨p, hp, _, hle⟩ := h 1 1 (by simp) (by simp [Real.one_rpow])
  have hT : OMA.S_oeis_a134546.T 1 1 = 1 := by
    simp [OMA.S_oeis_a134546.T, Finset.sum_range_succ]
  rw [hT] at hle
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hp.two_le.trans hle)
