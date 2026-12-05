import OMAStatements.S_oeis_a285697
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285697.main) := by
  intro h
  have hocc : OMA.S_oeis_a285697.occurrence 3 5 :=
    ⟨0, [false,true,false,true], [false,false,false], by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := h.2 3 5 hocc
  norm_num at this
