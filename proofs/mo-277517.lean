import OMAStatements.S_mo_277517

/-! Degree zero through two of the printed MacMahon product give
`N₁ = 1` and `N₂ = 11/4`. The Möbius correction at two is `5/2`. -/

open OMA.S_mo_277517

private theorem n_one : number 1 = 1 := by decide +kernel
private theorem n_two : number 2 = 11/4 := by decide +kernel
private theorem result_two : mobiusCorrection 2 = 5/2 := by
  have h : mobiusCorrection 2 = number 2 - number 1 / 4 := by decide +kernel
  rw [h, n_two, n_one]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277517.main) := by
  intro h
  have hc := h 2 (by decide)
  rw [result_two] at hc
  exact (by decide +kernel : ¬ ((5/2 : ℚ).den = 1)) hc
