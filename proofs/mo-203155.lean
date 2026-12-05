import OMAStatements.S_mo_203155

namespace OMA.P_mo_203155
open scoped NNReal

open OMA.S_mo_203155

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (f : ℕ → X ≃ₜ X)
      (L : ℕ → ℝ≥0) (K : ℝ≥0), (∀ j, LipschitzWith (L j) (f j)) →
      (∀ n, L (2*n + 2) * L (2*n + 1) ≤ K) →
      UniformEquicontinuous (fun (n : ℕ) (x : X) => f (2*n + 2) (f (2*n + 1) x)) := by
  intro X _ _ f L K hf hK
  apply Metric.uniformEquicontinuous_of_continuity_modulus (fun r => (K : ℝ) * r)
  · have hc : ContinuousAt (fun r : ℝ => (K : ℝ) * r) 0 := by fun_prop
    simpa only [mul_zero] using hc.tendsto
  · intro x y n
    exact (((hf (2*n + 2)).comp (hf (2*n + 1))).weaken (hK n)).dist_le_mul x y

end OMA.P_mo_203155

theorem OMA.solution : type_of% @OMA.S_mo_203155.main := OMA.P_mo_203155.main
