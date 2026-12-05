import OMAStatements.S_mo_298920

open MeasureTheory ProbabilityTheory OMA.S_mo_298920
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298920.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 1
  let P := gaussianReal 0 1
  have hZ : HasLaw (fun x : ℝ => x) (gaussianReal 0 1) P :=
    ⟨by fun_prop, Measure.map_id⟩
  have hneg : HasLaw (fun x : ℝ => -x) (gaussianReal 0 1) P :=
    ⟨by fun_prop, by simpa only [P, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))⟩
  have A := hF ℝ P (fun _ => 0) (fun _ => 1) (fun _ x => x) (fun _ => hZ)
  have B := hF ℝ P (fun _ => 0) (fun _ => 1) ![fun x : ℝ => x, fun x => -x]
    (by intro i; fin_cases i <;> first | exact hZ | exact hneg)
  have heq := congrArg Prod.fst (A.symm.trans B)
  change (∫ x, max x x ∂P) = ∫ x, max x (-x) ∂P at heq
  simp only [max_self, ← abs_eq_max_neg] at heq
  rw [show (∫ x : ℝ, x ∂P) = 0 from integral_id_gaussianReal] at heq
  clear h hF F A B hZ hneg
  have hi : Integrable (fun x : ℝ => |x|) P :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)).abs
  have hz := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => abs_nonneg x) hi).mp heq.symm
  have hn : ∀ᵐ x : ℝ ∂P, x ≠ 0 := by
    change ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ 0
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
    simp [ae_iff]
  have hf : ∀ᵐ x : ℝ ∂P, False := by
    filter_upwards [hz, hn] with x hx hx'
    exact hx' (abs_eq_zero.mp hx)
  have hzero : P = 0 := by simpa using hf
  have hmass : P Set.univ = 1 := measure_univ
  simp [hzero] at hmass
