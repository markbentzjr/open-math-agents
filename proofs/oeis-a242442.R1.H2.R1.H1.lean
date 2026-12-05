import OMAReductions.R_oeis_a242442_R1_H2_R1
import Mathlib

/-! Each `n ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a242442_R1_H2_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exfalso; omega
  · exact ⟨25, 1, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 9, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 7, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 11, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 11, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 9, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 13, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 13, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 11, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 9, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 13, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 9, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 3, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 7, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 15, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 15, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 7, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 7, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 3, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 5, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 15, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 17, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 5, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 17, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 17, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 17, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 3, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 19, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 1, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 7, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 19, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 5, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 15, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 19, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 21, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 15, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 13, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 21, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 7, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 13, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 21, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 21, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 23, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 3, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 23, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 5, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 1, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 23, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 21, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 1, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 15, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 1, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 17, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 19, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 17, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 15, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 23, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 5, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨27, 3, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 7, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 5, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 27, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 5, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨33, 1, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 27, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 1, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 3, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 27, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 5, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 13, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨39, 15, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 25, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 27, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 1, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 1, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 17, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 27, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 7, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 23, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 25, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 21, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨37, 13, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 19, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 9, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 31, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 25, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 31, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 5, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 11, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 31, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 11, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 31, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 25, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 17, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 15, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 1, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 5, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 29, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 19, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 13, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 27, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 19, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨35, 23, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 29, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 31, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 17, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 19, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 33, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 3, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 33, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 33, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 1, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 9, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 31, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 33, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 1, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 3, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 29, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 33, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 13, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 11, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨27, 23, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 11, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 35, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 17, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 31, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 33, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 35, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 11, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 35, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 35, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 23, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 35, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 35, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 9, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 31, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 1, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 11, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 37, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 35, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 35, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 37, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 37, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 37, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 29, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 17, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 37, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 29, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 27, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 37, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 21, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 31, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 11, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨31, 11, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 7, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 15, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 29, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 37, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 37, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 35, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 33, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 39, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 19, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 23, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 39, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 11, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 3, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 33, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 39, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 25, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 15, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 7, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 39, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 37, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨27, 3, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 17, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 31, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 1, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 39, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 37, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 27, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 29, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 5, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 39, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 35, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 41, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 13, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 37, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 25, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 41, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 39, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 33, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 41, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 15, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 3, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 31, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 5, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 39, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 35, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 1, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 13, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 37, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 19, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 41, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 5, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 31, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 31, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 41, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 33, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 43, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 41, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 43, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 39, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨51, 35, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 21, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 43, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 13, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 25, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 43, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 13, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 17, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 39, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 43, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 19, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨25, 43, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 41, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 25, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 43, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 41, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 37, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 27, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 19, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 7, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 43, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
