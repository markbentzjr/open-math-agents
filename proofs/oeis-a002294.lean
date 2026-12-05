import OMAStatements.S_oeis_a002294
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002294.main) := by
  first
    | decide
    | (intro h; have h0 := h 0; revert h0; decide)
    | (intro h; have h0 := h 1; revert h0; decide)
    | (intro h; have h0 := h 2; revert h0; decide)
    | (intro h; have h0 := h 0 0; revert h0; decide)
    | (intro h; have h0 := h 1 1; revert h0; decide)
    | (intro h; have h0 := h 0 1; revert h0; decide)
    | (intro h; have h0 := h 1 0; revert h0; decide)
    | (intro h; have h0 := h.1 0; revert h0; decide)
    | (intro h; have h0 := h.2 0; revert h0; decide)
    | (intro h; have h0 := h.1 1; revert h0; decide)
    | (intro h; have h0 := h.2 1; revert h0; decide)
    | (intro h; have h0 := h.1; revert h0; decide)
    | (intro h; have h0 := h.2; revert h0; decide)
    | (intro h; simpa using h 0)
    | (intro h; simpa using h 1)
    | (intro h; have h0 := h 0; simp_all)
    | (intro h; have h0 := h 0; omega)
    | (intro h; have h0 := h 1; omega)
    | (intro h; have h0 := h 0 (by decide); revert h0; decide)
    | (intro h; have h0 := h 1 (by decide); revert h0; decide)
    | (intro h; have h0 := h 2 (by decide); revert h0; decide)
    | (intro h; have h0 := h 3 (by decide); revert h0; decide)
