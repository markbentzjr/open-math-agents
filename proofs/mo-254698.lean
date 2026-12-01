import OMAStatements.S_mo_254698

open OMA.S_mo_254698

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  constructor
  · intro p hp
    rcases p with ⟨x, y, z⟩
    dsimp [V] at hp
    constructor
    · dsimp [V, g1]
      calc y * x - (-z) ^ 2 + 1 = x * y - z ^ 2 + 1 := by ring
      _ = 0 := hp
    · dsimp [V, g2]
      calc y * (x + y + 2 * z) - (-y - z) ^ 2 + 1 = x * y - z ^ 2 + 1 := by ring
      _ = 0 := hp
  · intro p
    rcases p with ⟨x, y, z⟩
    simp [g1]
