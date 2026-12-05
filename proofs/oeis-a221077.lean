import OMAStatements.S_oeis_a221077

open OMA.S_oeis_a221077

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221077.main) := by
  intro h
  have h1 : a 1 = 1 := by decide
  have h2 : a 2 = 8 := by decide
  have := h 2 1 Nat.prime_two le_rfl
  rw [h1, h2] at this
  exact absurd this (by decide)
