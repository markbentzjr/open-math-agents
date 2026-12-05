import OMAStatements.S_mo_435850

-- Same recurrence; simplify both equal-value indices at their point of use.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435850.main) := by
  intro h
  let a (i : ℕ) : ℤ := (i / 2 : ℕ)
  obtain ⟨M, r, _, ⟨i, hi⟩, hs⟩ := h 3 ![-1, 1, 1] a (by decide) (Or.inr rfl)
    (by intro i; simp [Fin.sum_univ_succ, a]; omega) 2 (by decide)
  have := hs (2 * (i / 2)) (2 * (i / 2) + 1)
    (by convert hi using 1; dsimp [a]; omega)
    (by convert hi using 1; dsimp [a]; omega)
  unfold Nat.ModEq at this
  omega
