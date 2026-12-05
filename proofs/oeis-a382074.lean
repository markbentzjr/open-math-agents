import OMAStatements.S_oeis_a382074
import Mathlib.Tactic

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382074.main) := by
  intro h
  have h6 := h.2.1
  have h0 : OMA.S_oeis_a382074.a 6 = 0 := by
    decide +kernel
  rw [h0] at h6
  omega
