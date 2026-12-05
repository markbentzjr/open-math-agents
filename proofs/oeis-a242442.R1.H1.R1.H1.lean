import OMAReductions.R_oeis_a242442_R1_H1_R1
import Mathlib

/-! Each `n ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a242442_R1_H1_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exact ⟨5, 3, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 11, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 11, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 11, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 5, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 3, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 9, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 13, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 11, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨35, 7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 7, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 7, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 3, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 13, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 11, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 15, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 9, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 17, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 9, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 17, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 5, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 13, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 17, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 15, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 15, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 3, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 19, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨27, 5, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 1, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 11, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 19, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 9, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 3, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 11, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨37, 5, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 9, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 21, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 3, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 7, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 21, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 5, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 11, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨59, 1, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 3, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 9, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 23, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 23, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 5, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 9, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 25, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 25, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 1, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 19, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 1, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 25, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 25, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 21, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 17, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 9, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 21, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 25, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 11, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 23, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 9, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 5, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 27, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 25, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 27, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 19, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 27, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 25, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 25, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨27, 25, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 29, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨27, 7, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 21, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 17, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 15, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 15, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨35, 25, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 23, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 11, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 1, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 27, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 31, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 15, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 27, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 7, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 3, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 19, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 15, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 21, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 11, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 21, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 15, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 29, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 3, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 23, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 27, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 15, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨31, 25, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 3, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 21, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 5, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 33, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 33, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 5, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 7, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 33, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 17, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 33, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 9, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 27, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 19, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 23, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 13, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 9, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 33, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 23, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 5, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 3, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 31, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 15, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 7, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 15, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 35, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 33, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 29, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 13, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 35, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 21, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 19, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 33, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 35, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 35, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 29, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 33, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 9, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 1, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 35, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 25, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 35, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 3, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 15, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 27, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 37, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 7, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 31, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 23, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 15, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 37, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 33, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 33, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 29, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 27, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 37, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 31, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 21, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 37, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 23, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 33, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 5, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 7, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 7, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 37, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 31, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 37, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 31, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 37, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 23, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 13, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 39, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 39, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 39, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 29, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 29, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 29, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 39, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 29, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 35, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 37, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 27, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 37, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 39, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 39, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 39, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 13, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 9, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 33, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 29, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 7, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 37, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 5, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 5, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 11, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 33, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 37, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 5, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 35, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 7, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 37, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 1, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 27, 149, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 41, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 13, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 25, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 39, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 41, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 25, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 41, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 1, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 1, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 35, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 17, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 3, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 3, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 41, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 39, 71, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 15, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 41, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 31, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 15, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 11, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 41, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 35, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 37, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 7, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 39, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 27, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 21, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 21, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 7, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 41, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 35, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 21, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 19, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 37, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 9, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 9, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 9, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 33, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 33, 131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 17, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 39, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 31, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 35, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 41, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 31, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 31, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 35, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨27, 5, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 3, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 17, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 11, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 11, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 37, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 43, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 43, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 41, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 43, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 41, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 23, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 33, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 25, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 25, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 35, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 35, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 19, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 11, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 43, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 13, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 13, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 27, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 25, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨15, 21, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 39, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 43, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 9, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 43, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 43, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 17, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 17, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 9, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨29, 39, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 43, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨17, 19, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 43, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 29, 161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨23, 41, 65, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 43, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 1, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 41, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 1, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 3, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 1, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨21, 43, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 11, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 15, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 15, 203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 39, 101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 5, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨41, 31, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 23, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨7, 5, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 37, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 21, 191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 31, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 31, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 43, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 41, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 41, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨19, 41, 77, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 7, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 27, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 19, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 19, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 41, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨9, 7, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨13, 43, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨1, 13, 209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 27, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨11, 19, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 43, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨5, 43, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · exact ⟨3, 39, 107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
