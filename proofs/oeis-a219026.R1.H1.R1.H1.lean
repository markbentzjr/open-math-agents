import OMAReductions.R_oeis_a219026_R1_H1_R1
import Mathlib

/-! Each `n ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a219026_R1_H1_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
  · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h1; decide
