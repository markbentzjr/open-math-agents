import OMAStatements.S_mo_391045
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391045.main := by
  intro u h1 h2
  unfold OMA.S_mo_391045.G
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin (Real.arccos u) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 - u ^ 2 := by
    rw [hs, Real.sin_arccos, Real.sq_sqrt]
    nlinarith
  have key : ∀ t : ℝ, HasDerivAt (fun t : ℝ =>
      u ^ 3 * (Real.cos t ^ 5 * Real.sin t / 6 + 5 / 24 * (Real.cos t ^ 3 * Real.sin t)
          + 5 / 16 * (Real.cos t * Real.sin t) + 5 / 16 * t)
        + 3 * u ^ 2 * s * (-(Real.cos t ^ 6) / 6)
        + 3 * u * s ^ 2 * (-(Real.cos t ^ 5 * Real.sin t) / 6
          + Real.cos t ^ 3 * Real.sin t / 24 + Real.cos t * Real.sin t / 16 + t / 16)
        + s ^ 3 * (-(Real.cos t ^ 4) / 4 + Real.cos t ^ 6 / 6))
      (Real.cos t ^ 3 * Real.cos (t - Real.arccos u) ^ 3) t := by
    intro t
    have hc := Real.hasDerivAt_cos t
    have hn := Real.hasDerivAt_sin t
    have ht := hasDerivAt_id t
    have A := ((((hc.pow 5).mul hn).div_const 6).add
      (((hc.pow 3).mul hn).const_mul (5 / 24 : ℝ))).add
      ((hc.mul hn).const_mul (5 / 16 : ℝ)) |>.add (ht.const_mul (5 / 16 : ℝ))
    have B := (hc.pow 6).neg.div_const 6
    have C := ((((hc.pow 5).mul hn).neg.div_const 6).add
      (((hc.pow 3).mul hn).div_const 24)).add
      ((hc.mul hn).div_const 16) |>.add (ht.div_const 16)
    have D := ((hc.pow 4).neg.div_const 4).add ((hc.pow 6).div_const 6)
    have H := (((A.const_mul (u ^ 3)).add (B.const_mul (3 * u ^ 2 * s))).add
      (C.const_mul (3 * u * s ^ 2))).add (D.const_mul (s ^ 3))
    refine H.congr_deriv ?_
    rw [Real.cos_sub, Real.cos_arccos h1 h2, ← hs]
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
    linear_combination (u ^ 3 * (-(5 / 6) * Real.cos t ^ 4 - 5 / 8 * Real.cos t ^ 2 - 5 / 16)
      + 3 * u * s ^ 2 * (-(Real.cos t ^ 4) / 6 - Real.cos t ^ 2 / 8 - 1 / 16)
      + s ^ 3 * (-(Real.cos t ^ 3 * Real.sin t))) * Real.sin_sq t
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => key t) ?_).trans ?_
  · apply Continuous.intervalIntegrable
    fun_prop
  · simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    linear_combination (3 * Real.pi * u / 8) * hs2
