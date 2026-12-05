import OMAStatements.S_mo_224953
import Mathlib

open OMA.S_mo_224953

theorem OMA.solution : type_of% @OMA.S_mo_224953.main := by
  rintro ⟨-, h⟩
  -- r = 19, s = 16, u = 15, v = 17
  have := (h 19 16 15 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
  apply this
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨10, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2, by norm_num, by norm_num, by norm_num⟩
