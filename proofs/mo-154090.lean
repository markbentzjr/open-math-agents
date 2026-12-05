import OMAStatements.S_mo_154090
import Mathlib

namespace OMA.P154090

open OMA.S_mo_154090
open MeasureTheory ProbabilityTheory
open scoped ENNReal


theorem main : ∀ (E : Type) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (p : Kernel E E) [IsMarkovKernel p],
    p ∘ₘ μ = μ → ∀ (q : ℝ≥0∞), 1 ≤ q → q < ⊤ → ∀ f : E → ℝ, MemLp f q μ →
    (∀ᵐ x ∂μ, Integrable f (p x)) ∧
      (∫ x, ∫ y, f y ∂p x ∂μ) = ∫ x, f x ∂μ := by
  intro E _ _ _ μ _ p _ hinv q hq _ f hf
  have hi : Integrable f (p ∘ₘ μ) := by simpa only [hinv] using hf.integrable hq
  refine ⟨Measure.ae_integrable_of_integrable_comp hi, ?_⟩
  conv_rhs => rw [← hinv, Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact (Kernel.integral_comp hi).symm

end OMA.P154090

theorem OMA.solution : type_of% @OMA.S_mo_154090.main := OMA.P154090.main
