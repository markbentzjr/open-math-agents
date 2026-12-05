import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1

namespace OMA.StableSort

private theorem two_commutes (xs : List (Fin 3)) :
    xs.filter (fun a => decide (a = 2)) ++ [2] =
      2 :: xs.filter (fun a => decide (a = 2)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 2
    · subst a
      simp [ih]
    · simp [h, ih]

end OMA.StableSort

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting OMA.StableSort in
theorem OMA.solution : OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1.H1 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 2
    · subst a
      simp [f, ih, List.append_assoc, two_commutes]
    · simp [f, h, ih]
