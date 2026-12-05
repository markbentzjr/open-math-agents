import OMAReductions.R_oeis_a352627_R1_H2_R1
import Mathlib

/-! Each `n ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a352627_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 3, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 1, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 2, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 1, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 5, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 3, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 0, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 1, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 2, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 0, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 3, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 9, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 9, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 2, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 12, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 8, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 1, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 2, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 5, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 12, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 4, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 14, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 5, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 0, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 6, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 7, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 5, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 10, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 0, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 1, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 12, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 15, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 14, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 13, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 8, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 15, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 11, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 3, 2, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 17, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 17, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 4, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 2, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 8, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 3, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 13, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 18, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 14, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 5, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 2, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 4, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 18, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 17, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 0, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 7, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 14, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 8, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 19, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 19, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 6, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 15, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 3, 2, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 1, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 11, 2, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 13, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 4, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 16, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 5, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 19, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 19, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 15, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 20, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 21, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 10, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 18, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 8, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 19, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 4, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 15, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 21, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 1, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 9, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 14, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 17, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 21, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 4, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 18, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 9, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 13, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 16, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 6, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 19, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 19, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 18, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 23, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 19, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 21, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 12, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 1, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 23, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 23, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 3, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 19, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 22, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 20, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 4, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 17, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 2, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 1, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 14, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 22, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 12, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 23, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 9, 2, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 17, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 1, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 1, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 13, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 18, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 25, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 22, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 5, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 20, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 25, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 25, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 0, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 21, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 4, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 11, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 4, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 13, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 18, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 26, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 21, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 3, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 23, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 23, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 24, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 12, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 5, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 15, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 23, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 14, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 13, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 21, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 26, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 18, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 3, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 21, 2, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 4, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 17, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 17, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 8, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 15, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 19, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 19, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 12, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 5, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 27, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 27, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 5, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 20, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 22, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 4, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 21, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 8, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 19, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 25, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 25, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 12, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 27, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 11, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 6, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 2, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 19, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 19, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 0, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 13, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 13, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 9, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 26, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 27, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 27, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 6, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 21, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 15, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 6, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 29, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 14, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨18, 23, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 20, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 27, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 29, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 29, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 12, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 21, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 17, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 17, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 24, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 6, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 22, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 1, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 11, 2, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 27, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 3, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 10, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 26, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 17, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 17, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 10, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 15, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 30, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 25, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 25, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 24, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 5, 2, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 11, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 11, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 0, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 17, 2, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 27, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 7, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 7, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨8, 30, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 17, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 19, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 19, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 24, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 25, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 15, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 15, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 28, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 21, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 21, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 14, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 0, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 31, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 9, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 9, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 26, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨44, 1, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 27, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 27, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨44, 2, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨44, 3, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 23, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 23, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 4, 1, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨32, 21, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 5, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 27, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 14, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨44, 5, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨44, 5, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 24, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 14, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
