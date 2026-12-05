import OMAStatements.S_mo_314096
import Mathlib

-- A = [[1, -1], [-1, 1]] is symmetric with A + Aᵀ = 2A positive semidefinite, and
-- P = (1/5) [[1, 2], [2, 4]] is the orthogonal projection onto the line spanned by (1, 2).
-- The (0, 0) entry of P A + Aᵀ P is -2/5 < 0, so P A + Aᵀ P is not positive semidefinite.

namespace OMA.P314096

open Matrix

noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

noncomputable def P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 5, 2 / 5; 2 / 5, 4 / 5]

theorem A_tr : Aᵀ = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A]

theorem P_tr : Pᵀ = P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P]

theorem P_idem : P * P = P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem sum_psd : (A + Aᵀ).PosSemidef := by
  rw [A_tr]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro x
    simp only [A, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
    nlinarith [sq_nonneg (x 0 - x 1)]

theorem entry : (P * A + Aᵀ * P) 0 0 = -2 / 5 := by
  rw [A_tr]
  simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

end OMA.P314096

open OMA.P314096 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314096.main) := by
  intro h
  have hpsd := h 2 A (by rw [A_tr]) sum_psd P P_idem P_tr
  have h0 := hpsd.diag_nonneg (i := 0)
  rw [entry] at h0
  norm_num at h0
