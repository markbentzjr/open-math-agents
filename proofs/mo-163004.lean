import OMAStatements.S_mo_163004
import Mathlib

open OMA.S_mo_163004

theorem OMA.solution : type_of% @OMA.S_mo_163004.main := by
  intro h
  have := h 3 3 2 12 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  revert this
  decide +kernel
