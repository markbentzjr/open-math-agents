import OMAStatements.S_oeis_a288731
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288731.main) := by
  intro h
  have hocc : OMA.S_oeis_a288731.occurrence 1 3 :=
    ⟨1, [false,false], [true,false,true,true,false,false,false], by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := h.2 1 3 hocc
  norm_num at this
