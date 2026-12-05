import OMAReductions.R_oeis_a352627_R1_H1_R1
import Mathlib

/-! Each `n ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a352627_R1_H1_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · exfalso; omega
  · exact ⟨1, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 4, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 2, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 4, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 8, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 2, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨12, 2, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 6, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 8, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 0, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 4, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 6, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 10, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 12, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 2, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 12, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 0, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 8, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 0, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 2, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 14, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨16, 12, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 8, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 2, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 16, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 14, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 4, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 10, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 2, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 10, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 4, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 12, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 4, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 14, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 14, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 10, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨24, 10, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 12, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨28, 0, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 4, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 4, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 20, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 20, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨0, 20, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 20, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 20, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 10, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 8, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 14, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 12, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 2, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 20, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 22, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 22, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 14, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 2, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 18, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 14, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 20, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 20, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 22, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 22, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 2, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 4, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 14, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 18, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 8, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 12, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 4, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 10, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 4, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 22, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 18, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨11, 0, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 10, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 24, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨4, 24, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 2, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 4, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 22, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 22, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 24, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 24, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 11, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 6, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨7, 24, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨20, 20, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 8, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 16, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 6, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 12, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 4, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 24, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 24, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 20, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 20, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 18, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 12, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 4, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 20, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 26, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 24, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 26, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 20, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 4, 1, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 22, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 22, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 8, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 2, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 26, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 26, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 10, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 12, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨19, 6, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 16, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 14, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 4, 3, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 16, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 8, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 14, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 8, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 16, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 26, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 26, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 16, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨23, 6, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 14, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 10, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 24, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 20, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 20, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 16, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 16, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 18, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 8, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 22, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨27, 22, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 20, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 26, 4, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 10, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 10, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨40, 8, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 22, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 16, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 16, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 0, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 10, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 11, 1, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 2, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 24, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 24, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 10, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 6, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 26, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨21, 26, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 30, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 30, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 8, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 30, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨5, 30, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨3, 20, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 12, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨25, 24, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 0, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 0, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 0, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 2, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 2, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 30, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 22, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 18, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 18, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 4, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 4, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 20, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 20, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 4, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15, 26, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨9, 20, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 24, 3, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 14, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨39, 14, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 6, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 6, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 22, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨31, 22, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 18, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨35, 14, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 4, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨30, 2, 1, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨33, 20, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 16, 1, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨17, 18, 0, 4, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 20, 0, 3, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 12, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 12, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 8, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 8, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨43, 6, 0, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨36, 16, 3, 2, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 24, 0, 0, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 24, 0, 1, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
