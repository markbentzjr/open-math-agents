import OMAStatements.S_mo_430088

open MeasureTheory Set


theorem OMA.solution : type_of% @OMA.S_mo_430088.main := by
  intro d n ρ F G τ w _ _ hF hG hGint hτ hw hsum hmix
  have he : F =ᵐ[ρ] fun x => ∑ i, w i • G (τ i x) := hmix
  have hm (i : Fin n) : Integrable (fun x => w i • G (τ i x)) ρ :=
    ((hτ i).integrable_comp_of_integrable hGint).smul (w i)
  have hFint : Integrable F ρ :=
    (integrable_finsetSum _ fun i _ => hm i).congr he.symm
  refine ⟨hFint, ?_⟩
  intro h hh hhG
  have hIntG : Integrable (fun x => h (G x)) ρ :=
    (integrable_map_measure hhG.aestronglyMeasurable hG.aemeasurable).mp hhG
  have hInt (i : Fin n) : Integrable (fun x => h (G (τ i x))) ρ :=
    (hτ i).integrable_comp_of_integrable hIntG
  have hEq (i : Fin n) :
      (∫ x, h (G (τ i x)) ∂ρ) = ∫ x, h (G x) ∂ρ := by
    have hm : AEStronglyMeasurable (fun x => h (G x)) (ρ.map (τ i)) := by
      rw [(hτ i).map_eq]
      exact hIntG.aestronglyMeasurable
    rw [← integral_map (hτ i).measurable.aemeasurable hm, (hτ i).map_eq]
  have hJ : (fun x => h (F x)) ≤ᵐ[ρ] (fun x => ∑ i, w i * h (G (τ i x))) := by
    filter_upwards [hmix] with x hx
    rw [hx]
    exact hh.map_sum_le (fun i _ => hw i) hsum (fun _ _ => mem_univ _)
  have hc : Continuous h := continuousOn_univ.mp (by simpa using hh.continuousOn_interior)
  obtain ⟨ℓ, c, hl, _⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ)
    (mem_univ (0 : EuclideanSpace ℝ (Fin d))) (show h 0 - 1 < h 0 by linarith)
    isClosed_univ (hc.lowerSemicontinuous.lowerSemicontinuousOn univ) hh
  have hLow (x : EuclideanSpace ℝ (Fin d)) : ℓ x + c ≤ h x := by
    simpa [RCLike.re_to_real] using hl ⟨x, mem_univ x⟩
  have hIntLow : Integrable (fun x => ℓ (F x) + c) ρ :=
    (ℓ.integrable_comp hFint).add (integrable_const c)
  have hIntSum : Integrable (fun x => ∑ i, w i * h (G (τ i x))) ρ :=
    integrable_finsetSum _ fun i _ => (hInt i).const_mul _
  have hIntF := integrable_of_le_of_le
    (hc.measurable.comp hF).aestronglyMeasurable
    (ae_of_all _ fun x => hLow (F x)) hJ hIntLow hIntSum
  have hhF := (integrable_map_measure hc.aestronglyMeasurable hF.aemeasurable).mpr hIntF
  refine ⟨hhF, ?_⟩
  rw [integral_map hF.aemeasurable hhF.aestronglyMeasurable,
    integral_map hG.aemeasurable hhG.aestronglyMeasurable]
  calc
    _ ≤ ∫ x, ∑ i, w i * h (G (τ i x)) ∂ρ :=
      integral_mono_ae hIntF hIntSum hJ
    _ = ∑ i, w i * ∫ x, h (G x) ∂ρ := by
      rw [integral_finsetSum _ fun i _ => (hInt i).const_mul _]
      simp_rw [integral_const_mul, hEq]
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

