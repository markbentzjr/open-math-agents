import OMAReductions.R_oeis_a069804_R1
import Mathlib

-- Step oeis-a069804.R1.H1: hypothesis H1 of reduction oeis-a069804.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a069804 in
theorem OMA.solution : OMA.R_oeis_a069804_R1.H1 := by
  unfold OMA.R_oeis_a069804_R1.H1
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  simp only [Set.mem_setOf_eq, IsPalindrome, IsNextPrime]
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r h1 h2; omega
  · refine ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r h1 h2; interval_cases r; norm_num
  · refine ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r h1 h2; interval_cases r; norm_num
  · refine ⟨by norm_num, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r h1 h2; interval_cases r <;> norm_num
  · refine ⟨by norm_num, 181, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r h1 h2; interval_cases r <;> norm_num
  · refine ⟨by norm_num, 787, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r h1 h2; interval_cases r <;> norm_num
  · refine ⟨by norm_num, 919, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r h1 h2; interval_cases r <;> norm_num
