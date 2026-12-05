import OMAReductions.R_oeis_a234429_R1_H3_R1
import Mathlib

open OMA.S_oeis_a234429
/-! Each `m ≤ 115` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a234429_R1_H3_R1.H1 := by
  intro m h0 h1 hN
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨67, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨167, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨887, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5477, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8167, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨70583, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨160583, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨298327, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2447437, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨4468333, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨26457133, by norm_num, by simp [OMA.S_oeis_a234429.digitSum]⟩
