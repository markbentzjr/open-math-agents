import OMAStatements.S_mo_224090
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224090.main) := by
  intro h
  let g : ℝ ≃ ℝ := {
    toFun := fun x ↦ x - 1
    invFun := fun x ↦ x + 1
    left_inv := fun x ↦ by ring
    right_inv := fun x ↦ by ring }
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hz : ∀ᵐ _t ∂μ, (0 : ℝ) ≤ 0 := Filter.Eventually.of_forall fun _ ↦ le_rfl
  have test (w : ℝ → ℝ) (hw : MemLp w 2 μ) :
      Integrable (fun t ↦ (0 - |w t|) * (0 - g.symm |w t|)) μ ∧
      0 ≤ ∫ t, (0 - |w t|) * (0 - g.symm |w t|) ∂μ := by
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    change Integrable (fun t ↦ (0 - |w t|) * (0 - (|w t| + 1))) μ ∧ _
    constructor
    · have eq (t : ℝ) : (0 - |w t|) * (0 - (|w t| + 1)) = w t ^ 2 + |w t| := by
        nlinarith [sq_abs (w t)]
      simp_rw [eq]
      exact hw.integrable_sq.add (hw.integrable (by norm_num : (1 : ENNReal) ≤ 2)).norm
    · apply integral_nonneg
      intro t
      change 0 ≤ (0 - |w t|) * (0 - (|w t| + 1))
      simp only [zero_sub, neg_mul_neg]
      positivity
  have H := h 1 (by norm_num) (fun _ ↦ 0) (fun _ ↦ 0) g hz hz test
  change ∀ᵐ _t ∂μ, (0 : ℝ) = 0 + 1 at H
  have hmass : μ Set.univ ≠ 0 := by
    norm_num [μ, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo]
  apply hmass
  have hnull := ae_iff.mp H
  simpa only [zero_add, zero_ne_one, not_false_eq_true, Set.setOf_true] using hnull
