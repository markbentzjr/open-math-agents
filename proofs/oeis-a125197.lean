import OMAStatements.S_oeis_a125197
import Mathlib

/-!
Disproof: the primes `3 < 7 < 13` with `n = 1` work. The six concatenations
`31, 13, 71, 17, 131, 113` are all prime, but `(3, 7, 13) ≠ (7, 13, 31)`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a125197.main) := by
  intro h
  have := h 3 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨1, by norm_num, by norm_num [OMA.S_oeis_a125197.cat], by norm_num [OMA.S_oeis_a125197.cat],
      by norm_num [OMA.S_oeis_a125197.cat], by norm_num [OMA.S_oeis_a125197.cat],
      by norm_num [OMA.S_oeis_a125197.cat], by norm_num [OMA.S_oeis_a125197.cat]⟩
  omega
