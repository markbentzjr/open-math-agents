import OMAStatements.S_mo_228710
import Mathlib

open OMA.S_mo_228710

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_228710.main := by
  constructor
  · ext x
    fin_cases x <;> decide +kernel
  · intro τ hτ x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl <;> (fin_cases x <;> decide +kernel)
