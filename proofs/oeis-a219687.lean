import OMAStatements.S_oeis_a219687

-- Original coefficient contradiction: @KoaOkano.
-- Normalize the lag and numerator at degree 16; the recurrence makes the same coefficient zero.
open OMA.S_oeis_a219687 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219687.main) := by
  rintro ⟨generatingFunction, recurrence⟩
  have coefficient := generatingFunction 16
  have atSixteen := recurrence 16 (by decide)
  simp [lag, numerator] at coefficient atSixteen
  omega
