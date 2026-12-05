import OMAStatements.S_mo_117005
import Mathlib

/-!
# Every integer is `x^2 - y^2 + z^2`

An odd integer `2 k + 1` is `(k + 1)^2 - k^2 + 0^2`, and an even integer `2 k` is
`k^2 - (k - 1)^2 + 1^2`. So all three exponents can be taken equal to 2, with signs `-` and `+`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_117005.main := by
  intro a
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := a.even_or_odd
  · exact ⟨k, k - 1, 1, 2, 2, 2, le_rfl, le_rfl, le_rfl, -1, 1, .inr rfl, .inl rfl, by ring⟩
  · exact ⟨k + 1, k, 0, 2, 2, 2, le_rfl, le_rfl, le_rfl, -1, 1, .inr rfl, .inl rfl, by ring⟩
