import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R1
import Mathlib

/-! Each `p ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a387947_R1_H2_R1_H1_R1.H1 := by
  intro p h0 h1 h2 hN
  have hlo : 51 ≤ p := by omega
  interval_cases p
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨103, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨113, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨113, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨131, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨139, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨137, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨157, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨173, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨193, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨199, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨197, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨211, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨197, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨223, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨251, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨257, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨271, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨277, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨293, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨293, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨313, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨317, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨331, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨337, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨353, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨359, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨379, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨383, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨389, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨397, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨421, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨443, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨449, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨457, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨463, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨467, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨479, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨499, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨509, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨523, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨523, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨541, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨509, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨557, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨563, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨577, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨613, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨619, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨617, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨631, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨661, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨673, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨691, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨683, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨701, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨709, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨733, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨743, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨757, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨761, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨773, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨773, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨797, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨809, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨829, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨839, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨859, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨863, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨877, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨883, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨887, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨911, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨919, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨911, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨929, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨953, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨971, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨977, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨997, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨997, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1013, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1039, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1031, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1061, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1093, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1109, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1123, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1129, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1103, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1153, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1171, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1181, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1193, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1201, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1213, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1223, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1231, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1237, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1259, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1279, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1283, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1291, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1303, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1307, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1321, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1319, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1327, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1361, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1381, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1399, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1409, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1433, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1453, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1451, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1451, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1483, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1499, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1511, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1511, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1523, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1543, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1571, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1583, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1613, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1621, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1637, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1637, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1637, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1657, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1669, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1697, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1709, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1709, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1723, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1753, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1759, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1721, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1759, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1811, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1811, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1823, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1847, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1873, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1879, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1889, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1901, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1933, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1933, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1951, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1951, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1979, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1993, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2017, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2017, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2029, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2039, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2053, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2063, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2069, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2089, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2099, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2113, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2111, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2137, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2153, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2179, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2141, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2179, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2203, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2213, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2213, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2243, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2243, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2297, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2297, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2311, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2341, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2357, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2371, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2383, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2399, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2423, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2423, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2441, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2447, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2459, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2473, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2477, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2503, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2551, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2557, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2557, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2557, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2579, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2593, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2593, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2591, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2609, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2633, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2633, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2633, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2719, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2731, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2741, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2753, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2797, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2803, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2843, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2851, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2857, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2861, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2861, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2879, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2897, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2903, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2917, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2939, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2957, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2963, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2971, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨2969, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2971, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2971, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3019, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3041, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3061, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3083, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3089, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3089, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3109, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3119, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3137, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3137, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3191, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3191, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3209, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3217, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3221, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3229, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3221, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3253, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3271, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3313, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3323, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3331, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3329, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3371, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3391, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3389, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3413, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3433, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3407, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3463, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3467, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3491, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3491, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3517, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3539, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3557, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3571, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3557, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3593, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3617, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3643, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3659, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3691, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3719, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3733, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3739, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3719, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3739, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3719, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3769, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3797, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3803, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3823, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3853, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3863, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3889, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3881, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3943, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3947, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3947, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3947, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3989, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3989, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
