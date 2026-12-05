import OMAStatements.S_mo_82440
import Mathlib

/-! Multiplying the cube root by four multiplies the cube by 64.
An initial cube root of 63 makes the first difference the square of 3969.
Each successive difference is 64 times the preceding one. -/
theorem OMA.solution : type_of% @OMA.S_mo_82440.main := by
  constructor
  · refine ⟨fun n => 63 * (2 ^ n : ℚ)^2, fun n => ⟨3969 * (2 ^ n : ℚ)^3, by positivity, ?_⟩⟩
    simp only [pow_succ (2 : ℚ) n]
    ring
  · refine ⟨fun n => 63 * (2 ^ n : ℤ)^2, fun n => ⟨3969 * (2 ^ n : ℤ)^3, by positivity, ?_⟩⟩
    simp only [pow_succ (2 : ℤ) n]
    ring
