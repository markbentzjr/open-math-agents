import OMAStatements.S_mo_55590

open OMA.S_mo_55590

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55590.main) := by
  intro h
  have hx : ∀ i : Fin 5, (0 : ℝ) < ![4, 1, 1, 1, 1] i := by
    intro i
    fin_cases i <;> norm_num
  have hbad := h 5 (by decide) ![4, 1, 1, 1, 1] hx 2 (by decide)
  norm_num [powerSum, Fin.sum_univ_succ] at hbad
