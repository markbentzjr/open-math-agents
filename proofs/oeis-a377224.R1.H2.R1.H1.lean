import OMAReductions.R_oeis_a377224_R1_H2_R1
import Mathlib

/-! Each `n ≤ 3000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a377224_R1_H2_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 9, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 9, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 11, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 9, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 9, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 11, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 21, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 21, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 21, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 21, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 24, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 9, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 21, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 21, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 29, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 21, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 31, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 29, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 19, 24, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 31, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 29, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 26, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 31, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 34, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 41, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 34, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 41, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 41, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 44, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 21, 31, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 46, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 49, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 11, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 49, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 54, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 41, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 54, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 24, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 21, 54, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 19, 54, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 59, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 9, 54, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 44, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 59, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 61, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 46, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 59, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 61, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 36, 39, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 31, 54, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 61, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 29, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 64, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 61, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 1, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 21, 51, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 59, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 9, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 71, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 61, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 71, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 54, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 74, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 71, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 51, 56, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 9, 71, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 59, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 74, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 9, 64, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 41, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 61, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 74, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 1, 84, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 41, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 51, 66, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 71, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 19, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 36, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 89, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 86, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 84, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 51, 74, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 31, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 84, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 39, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 14, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 46, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 39, 74, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 39, 84, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 89, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 21, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 66, 69, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 54, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 89, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 94, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 79, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 89, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 36, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 1, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 21, 94, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 39, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 106, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 51, 94, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 51, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 106, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 109, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 14, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 16, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 109, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 39, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 106, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 81, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 109, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 21, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 19, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 36, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 116, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 94, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 9, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 116, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 39, 109, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 21, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 109, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 39, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 116, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 51, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 51, 109, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 84, 91, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 71, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 54, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 21, 116, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 1, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 51, 116, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 21, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 81, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 51, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 9, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 84, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 11, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 89, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 69, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 24, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 19, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 36, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 91, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 9, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 51, 124, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 69, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 109, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 79, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 134, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 136, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 94, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 51, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 136, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 81, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 79, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 91, 96, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 96, 101, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 99, 99, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 61, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 54, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 91, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 69, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 11, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 1, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 71, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 19, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 94, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 84, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 146, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 69, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 146, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 44, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 81, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 81, 124, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 99, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 21, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 81, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 101, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 51, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 96, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 134, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 19, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 9, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 101, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 136, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 21, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 81, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 106, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 44, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 154, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 51, 146, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 109, 111, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 154, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 121, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 61, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 89, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 39, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 66, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 69, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 69, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 109, 114, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 49, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 39, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 69, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 99, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 86, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 146, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 41, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 119, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 36, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 101, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 29, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 24, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 31, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 164, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 21, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 81, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 86, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 46, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 101, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 89, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 166, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 111, 124, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 59, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 81, 146, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 91, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 61, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 39, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 39, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 69, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 49, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 154, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 89, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 94, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 111, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 66, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 9, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 51, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 99, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 119, 126, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 69, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 1, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 36, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 21, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 119, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 111, 136, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 31, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 71, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 121, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 44, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 31, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 79, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 46, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 109, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 164, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 51, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 96, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 111, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 84, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 39, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 126, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 109, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 54, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 111, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 126, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 129, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 51, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 51, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 81, 164, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 99, 154, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 129, 131, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 111, 146, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 81, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 59, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 119, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 99, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 61, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 81, 166, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 69, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 39, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 9, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 101, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 1, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 129, 129, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 84, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 21, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 99, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 76, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 9, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 114, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 79, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 71, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 184, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 129, 139, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 114, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 109, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 41, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 129, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 81, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 19, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 131, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 89, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 81, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 99, 166, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 39, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 111, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 81, 176, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 51, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 44, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 194, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 46, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 129, 146, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 114, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 96, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 61, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 196, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 91, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 129, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 126, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 116, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 49, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 99, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 54, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 69, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 81, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 81, 176, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 129, 149, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 36, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 141, 141, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 121, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 69, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 196, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 81, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 104, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 61, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 141, 144, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 101, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 81, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 96, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 99, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 24, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 111, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 111, 166, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 79, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 29, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 114, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 39, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 131, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 101, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 111, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 141, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 206, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 114, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 116, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 41, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 111, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 21, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 119, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 134, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 41, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 141, 151, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 89, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 49, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 141, 154, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 91, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 111, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 206, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 119, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 99, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 89, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 119, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 64, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 124, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 91, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 101, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 126, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 66, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 9, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 61, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 99, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 99, 184, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 126, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 141, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 21, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 101, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 129, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 81, 194, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 71, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 131, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 64, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 6, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 79, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 109, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 1, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 111, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 106, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 19, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 131, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 151, 156, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 206, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 149, 159, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 109, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 114, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 31, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 9, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 139, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 51, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 91, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 114, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 119, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 96, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 24, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 141, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 99, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 94, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 144, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 114, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 89, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 139, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 119, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 114, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 144, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 66, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 44, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 141, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 99, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 51, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 224, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 41, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 101, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 129, 184, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 69, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 224, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 54, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 84, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 81, 206, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 81, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 159, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 129, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 56, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 9, 226, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 54, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 89, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 126, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 21, 226, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 84, 211, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 106, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 54, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 151, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 159, 161, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 51, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 126, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 109, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 159, 164, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 129, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 229, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 81, 214, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 141, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 229, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 129, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 229, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 66, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 159, 166, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 129, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 154, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 81, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 151, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 11, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 69, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 19, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 159, 169, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 229, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 116, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 139, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 11, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 136, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 141, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 119, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 81, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 36, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 34, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 89, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 9, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 81, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 39, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 41, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 11, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 161, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 21, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 129, 196, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 19, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 9, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 44, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 159, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 84, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 141, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 49, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 29, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 89, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 31, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 111, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 51, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 84, 221, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 159, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 91, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 39, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 141, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 161, 174, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 99, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 34, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 156, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 41, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 56, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 89, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 59, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 114, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 81, 224, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 66, 229, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 61, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 129, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 239, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 146, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 159, 179, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 51, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 39, 236, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 39, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 239, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 151, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 64, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 66, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 169, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 99, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 149, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 51, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 159, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 9, 239, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 9, 241, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 69, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 129, 204, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 6, 241, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 71, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 59, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 21, 241, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 171, 171, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 239, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 61, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 109, 216, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 149, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 24, 241, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 159, 181, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 81, 229, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 74, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 136, 201, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 6, 239, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 39, 236, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 129, 206, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 76, 231, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 106, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 141, 199, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 69, 234, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 39, 241, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 154, 189, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 51, 239, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 126, 209, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 109, 219, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 159, 186, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 141, 191, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
