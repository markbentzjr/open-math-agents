import OMAStatements.S_mo_363686
import Mathlib

open OMA.S_mo_363686

/-- At ridge dimension the three correction terms vanish for both factorizations. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363686.main) := by
  intro h
  have hlt := h 12 2 6 4 3 4 5 10 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
  have h₁ : faces 2 6 4 10 = 91 := by decide
  have h₂ : faces 3 4 5 10 = 91 := by decide
  omega
