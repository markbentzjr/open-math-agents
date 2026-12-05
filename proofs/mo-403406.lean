import OMAStatements.S_mo_403406
import Mathlib

open OMA.S_mo_403406 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_403406.main := by
  intro 𝕜 E _ _ _ _ _ _ _ hE A hs hits ε hε
  let C := closedConvexHull ℝ (thick A ε)
  have hc : Convex ℝ C := convex_closedConvexHull ..
  have incl : A ⊆ C := by
    intro x hx
    apply subset_closedConvexHull (𝕜 := ℝ) (s := thick A ε)
    exact ⟨hs x hx, x, hx, by simpa using hε⟩
  have ht : ¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) := fun _ =>
    hE (Submodule.topEquiv (R := 𝕜) (M := E)).finiteDimensional
  have hzero : (0 : E) ∈ C := by
    by_contra h
    obtain ⟨f, u, hu, hC⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜)
      hc (isClosed_closedConvexHull ..) h
    have hk : ¬ FiniteDimensional 𝕜 f.ker := by
      intro hker
      let : FiniteDimensional 𝕜 (E ⧸ f.ker) :=
        f.toLinearMap.quotKerEquivRange.symm.finiteDimensional
      exact hE (Module.Finite.of_submodule_quotient f.ker)
    obtain ⟨x, hx, hker⟩ := hits f.ker f.isClosed_ker hk
    have heq : f x = 0 := hker
    have hh := hC x (incl hx)
    simp [heq] at hh
    simpa using (lt_trans hu hh)
  obtain ⟨a, ha, _⟩ := hits ⊤ isClosed_univ ht
  let p : E := (1 / 2 : ℝ) • a
  have hp : ‖p‖ = 1 / 2 := by
    simp [p, norm_smul, hs a ha]
  have hp0 : ‖p‖ ≠ 0 := by rw [hp]; norm_num
  have hpa : ‖p‖⁻¹ • p = a := by rw [hp]; simp [p, smul_smul]
  have hcont : ContinuousAt (fun x : E => dist (‖x‖⁻¹ • x) a) p := by fun_prop (disch := assumption)
  have hnear : ∀ᶠ x in 𝓝 p, dist (‖x‖⁻¹ • x) a < ε :=
    hcont.eventually_lt continuousAt_const (by simpa [hpa] using hε)
  have hpos : ∀ᶠ x in 𝓝 p, 0 < ‖x‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt (by rw [hp]; norm_num)
  have hsmall : ∀ᶠ x in 𝓝 p, ‖x‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by rw [hp]; norm_num)
  have hpC : p ∈ interior C := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hnear, hpos, hsmall] with x hx hposx hsmallx
    have hxC : ‖x‖⁻¹ • x ∈ C := by
      apply subset_closedConvexHull (𝕜 := ℝ) (s := thick A ε)
      exact ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hposx),
        inv_mul_cancel₀ hposx.ne'], a, ha, hx⟩
    simpa [smul_smul, hposx.ne'] using
      hc.smul_mem_of_zero_mem hzero hxC ⟨hposx.le, hsmallx.le⟩
  refine ⟨⊤, isClosed_univ, ht, ⟨⟨p, Submodule.mem_top⟩, ?_⟩⟩
  exact preimage_interior_subset_interior_preimage continuous_subtype_val hpC
