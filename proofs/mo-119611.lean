import OMAStatements.S_mo_119611
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn0 hn300
  interval_cases n <;> decide +kernel
