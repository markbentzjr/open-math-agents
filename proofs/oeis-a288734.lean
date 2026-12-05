import OMAStatements.S_oeis_a288734
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288734.main) := by
  intro h
  have hocc : OMA.S_oeis_a288734.occurrence 1 2 :=
    ⟨0, [true], [false,false], by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := h.2 1 2 hocc
  norm_num at this
