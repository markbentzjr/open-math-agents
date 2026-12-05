import OMAStatements.S_mse_2304557

open OMA.S_mse_2304557

private def smallMatrix : Matrix (Fin 8) (Fin 8) ℕ :=
  !![0,0,1,0,0,0,1,1;
     0,1,0,0,0,1,1,0;
     1,0,0,0,1,1,0,0;
     0,0,0,1,1,0,0,0;
     0,0,1,1,0,0,0,0;
     0,1,1,0,0,0,0,0;
     1,1,0,0,0,0,0,0;
     1,0,0,0,0,0,0,1]

private theorem entry_eq (i j : Fin 8) : entry i j = smallMatrix i j := by
  unfold entry smallMatrix
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mse_2304557.main := by
  intro x hx
  have hsq : x^2 = x + 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rcases hx with rfl | rfl <;> nlinarith
  let v : Fin 8 → ℝ := ![x-1, 1-x, 0, x-2, 3-2*x, x-2, 0, 1]
  refine ⟨v, ?_, ?_⟩
  · intro h
    have hv := congrFun h (7 : Fin 8)
    change (1 : ℝ) = 0 at hv
    exact one_ne_zero hv
  · funext i
    fin_cases i <;>
      simp [v, matrix, entry_eq, smallMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      nlinarith