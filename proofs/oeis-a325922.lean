import OMAStatements.S_oeis_a325922
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325922.main) := by
  intro h
  have := h 1
  simp [OMA.S_oeis_a325922.a, OMA.S_oeis_a325922.oddHumps, OMA.S_oeis_a325922.exc,
    OMA.S_oeis_a325922.meander] at this
