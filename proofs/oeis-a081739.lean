import OMAStatements.S_oeis_a081739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a081739.main := by
  intro n _
  unfold OMA.S_oeis_a081739.a
  unfold OMA.S_oeis_a081739.b
  field_simp
  ring
