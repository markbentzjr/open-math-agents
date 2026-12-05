import OMAStatements.S_oeis_a288735
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288735.main) := by
  intro h
  have hocc : OMA.S_oeis_a288735.occurrence 1 1 :=
    ⟨0, [], [false,false,false], by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := h.2 1 1 hocc
  norm_num at this
