import OMAStatements.S_mo_187396
import Mathlib

open OMA.S_mo_187396

theorem OMA.solution : type_of% @OMA.S_mo_187396.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · have h0 : ∑ i ∈ Finset.range (n + 1), (1 - 1 : ℝ) ^ i = 1 := by
      rw [Finset.sum_range_succ']
      simp
    have h1 : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i = (n : ℝ) + 1 := by
      simp
    rw [h0, h1]
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  · intro p
    simp [Finset.sum_range_succ]
    ring
