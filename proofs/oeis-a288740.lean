import OMAStatements.S_oeis_a288740
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288740.main) := by
  intro h
  have hocc : OMA.S_oeis_a288740.occurrence 2 3 :=
    ⟨0, [false,true], [false,false,false], by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := h.2 2 3 hocc
  norm_num at this
