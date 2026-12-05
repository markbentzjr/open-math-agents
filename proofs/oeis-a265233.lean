import OMAStatements.S_oeis_a265233
import Mathlib

/-!
The statement as formalized fails at the instance n = 3.
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a265233.main) := by
  intro h
  have h' := h 3
  revert h'
  decide +kernel
