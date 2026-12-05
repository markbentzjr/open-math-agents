import OMAStatements.S_mo_19905

theorem OMA.solution : type_of% @OMA.S_mo_19905.main := by
  intro p hp hsum c r
  constructor
  · rintro ⟨g, b, ⟨hg, hb, _, hobs⟩, rfl⟩
    refine ⟨by linarith [hobs c], fun i => ?_⟩
    linarith [hb i, hobs i, hobs c]
  · rintro ⟨hu, hl⟩
    let d := p c - r
    refine ⟨4 * d, fun i => p i - d, ⟨by dsimp [d]; linarith, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp [d]
      linarith [hl i]
    · rw [Finset.sum_sub_distrib, hsum]
      simp <;> ring
    · intro i
      ring
    · dsimp [d]
      ring
