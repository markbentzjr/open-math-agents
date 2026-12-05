import OMAStatements.S_mse_2908755
import Mathlib

open MeasureTheory
open OMA.S_mse_2908755 (favorableCenters)

theorem OMA.solution : type_of% @OMA.S_mse_2908755.main := by
  intro p
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    letI : IsProbabilityMeasure μ := hμ
    exact prob_le_one
  · intro hp
    let inside : ℝ × ℝ := (1, 1)
    let outside : ℝ × ℝ := (0, 0)
    let μ : Measure (ℝ × ℝ) :=
      p • Measure.dirac inside + (1 - p) • Measure.dirac outside
    have hin : inside ∈ favorableCenters := by
      norm_num [inside, favorableCenters]
    have hout : outside ∉ favorableCenters := by
      norm_num [outside, favorableCenters]
    have hs : MeasurableSet favorableCenters := measurableSet_Icc.prod measurableSet_Icc
    refine ⟨μ, ⟨?_⟩, ?_⟩
    · simpa [μ, Measure.add_apply, Measure.smul_apply] using add_tsub_cancel_of_le hp
    · simp [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, hin, hout]
