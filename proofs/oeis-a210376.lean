import OMAStatements.S_oeis_a210376
import Mathlib
open OMA.S_oeis_a210376 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210376.main) := by
  rintro ⟨_, c, r⟩
  have h2 : (a 2 : ℤ) = 10 := by norm_cast
  have h3 := c 3 (by decide)
  have h4 := c 4 (by decide)
  have h5 := c 5 (by decide)
  have h6 := c 6 (by decide)
  have h := r 6 (by decide)
  norm_num at h3 h4 h5 h6 h
  omega
