import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1
import Mathlib

/-! Each `t ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H2_R1.H1 := by
  intro t h0 h1 hN
  interval_cases t
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h1
