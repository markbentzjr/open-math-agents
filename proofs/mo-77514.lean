import OMAStatements.S_mo_77514
import Mathlib

open OMA.S_mo_77514

namespace MO77514

theorem solve : ∀ k : ℤ, ∃ f : ℝ → ℝ, (∃ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), f x ≠ 0) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ∫ y in (0 : ℝ)..(Real.pi / 2 - x), f y = (1 / (4 * (k : ℝ) + 1)) * f x := by
  intro k
  set a : ℝ := 4 * (k : ℝ) + 1 with ha
  have ha0 : a ≠ 0 := by
    intro h
    rw [ha] at h
    have h' : (4 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  refine ⟨fun y => Real.cos (a * y), ⟨0, ⟨le_refl 0, by positivity⟩, by simp⟩, ?_⟩
  intro x _
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) ha0, integral_cos,
    mul_zero, Real.sin_zero, sub_zero]
  have : a * (Real.pi / 2 - x) = (Real.pi / 2 - a * x) + (k : ℝ) * (2 * Real.pi) := by
    rw [ha]; ring
  rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two_sub, smul_eq_mul, one_div]

end MO77514

theorem OMA.solution : type_of% @OMA.S_mo_77514.main := MO77514.solve
