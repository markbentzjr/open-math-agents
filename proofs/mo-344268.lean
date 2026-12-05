import OMAStatements.S_mo_344268
import Mathlib

open OMA.S_mo_344268

theorem OMA.solution : type_of% @OMA.S_mo_344268.main := by
  intro z₁ z₂ z hz1 hz2 _ _ _ hz
  set c := max (‖1 - z₁‖ / (1 - ‖z₁‖)) (‖1 - z₂‖ / (1 - ‖z₂‖)) with hcdef
  have hc0 : 0 ≤ c := le_max_of_le_left (div_nonneg (norm_nonneg _) (by linarith))
  have hS : Convex ℝ {w : ℂ | ‖1 - w‖ + c * ‖w‖ ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : (1 : ℂ) - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [Complex.real_smul]
      linear_combination (-1 : ℂ) * hab'
    have n1 : ‖a • (1 - x) + b • (1 - y)‖ ≤ a * ‖1 - x‖ + b * ‖1 - y‖ := by
      calc _ ≤ ‖a • (1 - x)‖ + ‖b • (1 - y)‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have n2 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hcab : c * a + c * b = c := by rw [← mul_add, hab, mul_one]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left n2 hc0, mul_le_mul_of_nonneg_left hx ha,
      mul_le_mul_of_nonneg_left hy hb]
  have hsub : ({z₁, z₂, 1} : Set ℂ) ⊆ {w : ℂ | ‖1 - w‖ + c * ‖w‖ ≤ c} := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    simp only [Set.mem_setOf_eq]
    rcases hw with rfl | rfl | rfl
    · have h : ‖1 - w‖ / (1 - ‖w‖) ≤ c := le_max_left _ _
      rw [div_le_iff₀ (by linarith)] at h
      nlinarith
    · have h : ‖1 - w‖ / (1 - ‖w‖) ≤ c := le_max_right _ _
      rw [div_le_iff₀ (by linarith)] at h
      nlinarith
    · simp
  have hz' := (convexHull_min hsub hS) hz
  simp only [Set.mem_setOf_eq] at hz'
  rcases lt_or_ge ‖z‖ 1 with h | h
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have h1z : ‖1 - z‖ ≤ 0 := by nlinarith [mul_nonneg hc0 (sub_nonneg.2 h)]
    have h0 : ‖1 - z‖ = 0 := le_antisymm h1z (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at h0
    subst h0
    simpa using hc0
