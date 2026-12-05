import OMAReductions.R_oeis_a234429_R1_H1_R1
import Mathlib

open OMA.S_oeis_a234429
/-! Each `m ≤ 109` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a234429_R1_H1_R1.H1 := by
  intro m h0 h1 hN
  interval_cases m
  · exact ⟨19, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨163, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨433, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨883, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5167, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17317, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨59833, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨141067, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨882433, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3143087, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨12957083, by norm_num, by norm_num [OMA.S_oeis_a234429.digitSum]⟩
