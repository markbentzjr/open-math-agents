import OMAStatements.S_mo_299756

theorem OMA.solution : type_of% @OMA.S_mo_299756.main := by
  intro R _ m
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨OMA.S_mo_299756.diagMap x, ?_⟩
    rw [← hx]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_299756.diagMap, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨X, hX⟩
    refine ⟨X.det, ?_⟩
    calc
      X.det * X.det = (X * X).det := (Matrix.det_mul X X).symm
      _ = (OMA.S_mo_299756.diagMap m).det :=
        congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A.det) hX
      _ = m := by
        simp [OMA.S_mo_299756.diagMap, Matrix.det_fin_two]
