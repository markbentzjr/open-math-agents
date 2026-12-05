import OMAStatements.S_mo_406234

open OMA.S_mo_406234

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406234.main) := by
  intro claim
  let X : Matrix (Fin 16) (Fin 2) ℝ :=
    fun i => ![4/5, if i.val < 8 then 3/5 else -(3/5)]
  let v : Fin 2 → ℝ := ![256/25, 144/25]
  have unitRows : ∀ i, ∑ j, (X i j)^2 = 1 := by
    intro i
    by_cases hi : i.val < 8 <;> norm_num [X, Fin.sum_univ_two, hi]
  have gram : X.transpose * X = diagonal v := by
    ext i j
    change (∑ k, X k i * X k j) = diagonal v i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, X, v, Fin.sum_univ_succ]
  have sorted : Antitone v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [v] at *
  have result := claim 16 1 X 1 v unitRows (by simp) (by simpa using gram) sorted
    (by norm_num [v, Fin.last])
  have none : perpCount X 1 = 0 := by
    classical
    simp [perpCount, Matrix.one_apply, X]
  rw [none] at result
  norm_num at result
