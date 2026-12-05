import OMAStatements.S_mo_451828
import Mathlib

open OMA.S_mo_451828

theorem OMA.solution : type_of% @OMA.S_mo_451828.main := by
  intro b
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv : b⁻¹ = (3 - Real.sqrt 5) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    simp only [b]
    linear_combination (-1 / 4 : ℝ) * hs
  rw [hinv]
  simp only [b]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · ring
  · linear_combination (1 / 2 : ℝ) * hs
