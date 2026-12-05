import OMAReductions.R_mo_439892_R1_H2_R1
import Mathlib

/-! Each `p ≤ 3000` is settled by an explicit pair of primes (`norm_num`); other cases contradict a hypothesis. -/

theorem OMA.solution : OMA.R_mo_439892_R1_H2_R1.H1 := by
  intro _ p h0 h1 h2 hN
  interval_cases p
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · omega
  · exfalso; norm_num at h0
  · exact ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 139, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 167, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 173, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 181, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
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
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 233, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 241, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 251, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 257, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 263, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 283, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 337, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 353, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 383, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 409, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 421, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 443, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · exact ⟨13, 467, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 503, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 509, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 547, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 557, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 563, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 577, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 587, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 593, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 631, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 647, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 653, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 677, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 691, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 709, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 787, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 797, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 811, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 829, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 919, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 941, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 947, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 971, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 977, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1013, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1021, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1039, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1051, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1097, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1103, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨23, 1129, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1153, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1171, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1181, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1187, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1217, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1223, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1249, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨19, 1259, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1283, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · exact ⟨13, 1307, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨41, 1321, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1361, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1367, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1399, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1433, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1471, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1493, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 1499, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 1511, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1553, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1601, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1613, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1627, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1699, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 1709, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1723, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1801, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 1811, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨17, 1831, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 1879, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 1889, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1901, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1907, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨19, 1913, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨17, 1933, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨23, 1951, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 1973, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2017, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2029, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2053, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2063, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 2069, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2089, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 2099, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨17, 2113, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2143, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2207, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨17, 2221, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨17, 2251, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · exact ⟨13, 2297, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨23, 2311, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2333, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2351, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2393, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 2399, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2411, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2417, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2441, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 2447, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2521, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2543, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨23, 2557, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 2579, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨17, 2593, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · exact ⟨13, 2621, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2647, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2693, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2719, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2731, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2767, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 2777, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨17, 2803, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2837, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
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
  · exact ⟨19, 2861, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2887, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2897, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2903, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11, 2917, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, 2927, by norm_num, by norm_num, by norm_num⟩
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
  · omega
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h2
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2957, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7, 2963, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · omega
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
  · exact ⟨29, 2971, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
