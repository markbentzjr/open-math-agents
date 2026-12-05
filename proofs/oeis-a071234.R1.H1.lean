import OMAReductions.R_oeis_a071234_R1

-- Step oeis-a071234.R1.H1: hypothesis H1 of reduction oeis-a071234.R1
-- Credit: @loopstudioapp
-- The three cases n = 0, 1, 2 (2n + 1 = 1, 3, 5) have the witnesses 11, 3, 5.

open OMA.S_oeis_a071234 in
theorem OMA.solution : OMA.R_oeis_a071234_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨11, by norm_num, by
      first
      | decide
      | norm_num [BeginsAndEndsWith, msbDigits]
      | simp [BeginsAndEndsWith, msbDigits, List.IsPrefix, List.IsSuffix]⟩
  · exact ⟨3, by norm_num, by
      first
      | decide
      | norm_num [BeginsAndEndsWith, msbDigits]
      | simp [BeginsAndEndsWith, msbDigits]⟩
  · exact ⟨5, by norm_num, by
      first
      | decide
      | norm_num [BeginsAndEndsWith, msbDigits]
      | simp [BeginsAndEndsWith, msbDigits]⟩
