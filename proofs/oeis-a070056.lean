import OMAStatements.S_oeis_a070056
import Mathlib

/-!
The statement as formalized fails at the instance n = 2.
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070056.main) := by
  intro h
  have h' := h 2
  revert h'
  decide +kernel
