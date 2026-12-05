import OMAStatements.S_mo_462860
import Mathlib

namespace OMA.P_mo_462860

open TopologicalSpace OMA.S_mo_462860

/-- The unit vector of the line. -/
noncomputable def e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The centres of the bumps. -/
noncomputable def ctr (k : ℕ) : EuclideanSpace ℝ (Fin 1) := ((3 * k : ℕ) : ℝ) • e

/-- A bump around `ctr k` of outer radius `1`. -/
noncomputable def bump (k : ℕ) : ContDiffBump (ctr k) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The bumps as test functions on the line. -/
noncomputable def phi (k : ℕ) : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ⊤ :=
  ⟨bump k, (bump k).contDiff, (bump k).hasCompactSupport, by simp⟩

lemma phi_coe (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : phi k x = bump k x := rfl

lemma dist_ctr {j k : ℕ} (h : j ≠ k) : 1 ≤ dist (ctr j) (ctr k) := by
  rw [dist_eq_norm, ctr, ctr, ← sub_smul, norm_smul, e, EuclideanSpace.norm_single, norm_one,
    mul_one, Real.norm_eq_abs]
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have : ((3 * j : ℕ) : ℝ) + 3 ≤ ((3 * k : ℕ) : ℝ) := by
      have : 3 * j + 3 ≤ 3 * k := by omega
      exact_mod_cast this
    rw [abs_of_neg (by linarith)]; linarith
  · have : ((3 * k : ℕ) : ℝ) + 3 ≤ ((3 * j : ℕ) : ℝ) := by
      have : 3 * k + 3 ≤ 3 * j := by omega
      exact_mod_cast this
    rw [abs_of_pos (by linarith)]; linarith

lemma phi_ctr (j k : ℕ) : phi k (ctr j) = if j = k then 1 else 0 := by
  rw [phi_coe]
  split_ifs with h
  · subst h
    exact (bump j).one_of_mem_closedBall (by simp [bump])
  · exact (bump k).zero_of_le_dist (by simpa [bump] using dist_ctr h)

/-- Evaluation at a point as a linear map. -/
noncomputable def ev (x : EuclideanSpace ℝ (Fin 1)) :
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ⊤ →ₗ[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).toLinearMap ∘ₗ
    (TestFunction.toBoundedContinuousFunctionCLM ℝ).toLinearMap

lemma ev_apply (x : EuclideanSpace ℝ (Fin 1))
    (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ⊤) : ev x φ = φ x := rfl

lemma phi_li : LinearIndependent ℝ phi := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (ev (ctr i)) hg
  rw [map_sum, map_zero] at this
  simp only [map_smul, ev_apply, phi_ctr, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_ite_eq] at this
  simpa [hi] using this

end OMA.P_mo_462860

open TopologicalSpace OMA.S_mo_462860 OMA.P_mo_462860 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462860.main) := by
  intro h
  have h1 := h 1 ⊤
  let T := (TestFunction.toBoundedContinuousFunctionCLM ℝ :
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ⊤ →L[ℝ] _)
  have hU : T ⁻¹' Metric.ball 0 1 ∈ @nhds _ (weakTop ⊤) 0 := by
    rw [← h1]
    exact IsOpen.mem_nhds (Metric.isOpen_ball.preimage T.continuous) (by simp)
  rw [weakTop, nhds_iInf, Filter.mem_iInf] at hU
  obtain ⟨I, Ifin, V, hV, hUeq⟩ := hU
  have : Finite I := Ifin.to_subtype
  let L : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ⊤ →ₗ[ℝ] (I → ℝ) :=
    LinearMap.pi (fun i => i.1.1)
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    have hmem : ∀ c : ℝ, c • φ ∈ T ⁻¹' Metric.ball 0 1 := by
      intro c
      rw [hUeq, Set.mem_iInter]
      intro i
      have hi := hV i
      rw [nhds_induced, Filter.mem_comap] at hi
      obtain ⟨W, hW, hWV⟩ := hi
      apply hWV
      have h0 : i.1.1 φ = 0 := congrFun hφ i
      show i.1.1 (c • φ) ∈ W
      rw [map_smul, h0, smul_zero]
      have := mem_of_mem_nhds hW
      rwa [map_zero] at this
    have hT : T φ = 0 := by
      by_contra hne
      have hpos : 0 < ‖T φ‖ := norm_pos_iff.mpr hne
      have := hmem (2 / ‖T φ‖)
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul,
        Real.norm_eq_abs] at this
      rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hpos.ne'] at this
      norm_num at this
    exact TestFunction.injective_toBoundedContinuousFunctionCLM ℝ (by rw [hT, map_zero])
  have hli := phi_li.map' L hker
  exact Module.Finite.not_linearIndependent_of_infinite _ hli
