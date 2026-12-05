import OMAStatements.S_oeis_a288737
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288737.main) := by
  intro h
  have hocc : OMA.S_oeis_a288737.occurrence 1 1 :=
    ⟨0, [], [true,true,false,false,false], by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := h.2 1 1 hocc
  norm_num at this
