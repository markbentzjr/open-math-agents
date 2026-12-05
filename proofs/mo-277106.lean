import OMAStatements.S_mo_277106
import Mathlib

open OMA.S_mo_277106

theorem OMA.solution : type_of% @OMA.S_mo_277106.main := by
  refine ⟨Matrix.of ![![x 0 + x 1, x 4 + x 5], ![-(x 6 + x 7), x 2 + x 3]], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0, 1, Or.inl rfl⟩
    · exact ⟨4, 5, Or.inl rfl⟩
    · exact ⟨6, 7, Or.inr rfl⟩
    · exact ⟨2, 3, Or.inl rfl⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    ring
