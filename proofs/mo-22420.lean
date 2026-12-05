import OMAStatements.S_mo_22420
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_22420.main := by
  intro n hn p hp
  rw [Finset.mem_Icc] at hn
  rcases hn with ⟨hn1, hn4⟩
  rw [Finset.mem_range] at hp
  interval_cases n <;> interval_cases p <;> decide +kernel
