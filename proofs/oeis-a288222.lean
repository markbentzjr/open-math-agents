import OMAStatements.S_oeis_a288222
import Mathlib

/-!
The statement asks for a real number `m` with `0 < m - a n / n` and `m - a n / n < 0` for every
`n ≥ 1`. No real number is both positive and negative, so already `n = 1` is impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288222.main) := by
  rintro ⟨m, -, -, h⟩
  have h1 := h 1 le_rfl
  linarith [h1.1, h1.2]
