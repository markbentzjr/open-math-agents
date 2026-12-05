import OMAStatements.S_mo_285544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285544.main := by
  intro h
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let N' : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
  have hNN : N' * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N', Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : N⁻¹ = N' := Matrix.inv_eq_left_inv hNN
  have hdet : IsUnit N.det := by
    simp [N, Matrix.det_fin_two]
  obtain ⟨l, m, hlm⟩ := h 2 1 N (by simp) hdet (by
    intro i j
    rw [hinv]
    fin_cases i <;> fin_cases j <;> simp [N, N'])
  rcases hlm with hlm | hlm
  · have := hlm 0 1
    simp [N] at this
  · have := hlm 0 1
    simp [N] at this
