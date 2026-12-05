import OMAStatements.S_mo_461248
import Mathlib

open OMA.S_mo_461248

theorem OMA.solution : type_of% @OMA.S_mo_461248.main := by
  intro n h1 h2
  interval_cases n
  · exact ⟨![1], ![1], ![1], by decide, by decide, by decide, by decide⟩
  · exact ⟨![-1, 1], ![-1, 1], ![-1, -1], by decide, by decide, by decide, by decide⟩
  · exact ⟨![-1, 1, 1], ![-1, 1, 1], ![-1, 1, 1], by decide, by decide, by decide, by decide⟩
  · exact ⟨![-1, -1, 1, 1], ![1, 1, -1, 1], ![-1, 1, -1, 1], by decide, by decide, by decide, by decide⟩
  · exact ⟨![-1, -1, 1, 1, 1], ![-1, 1, -1, 1, 1], ![-1, 1, -1, 1, 1], by decide, by decide, by decide, by decide⟩
  · exact ⟨![-1, -1, 1, -1, 1, 1], ![1, -1, -1, -1, 1, 1], ![-1, 1, 1, 1, -1, 1], by decide, by decide, by decide, by decide⟩
  · exact ⟨![-1, -1, 1, -1, 1, 1, 1], ![-1, -1, 1, -1, 1, 1, 1], ![-1, -1, 1, -1, 1, 1, 1], by decide, by decide, by decide, by decide⟩
