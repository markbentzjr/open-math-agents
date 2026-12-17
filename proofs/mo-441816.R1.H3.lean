import OMAReductions.R_mo_441816_R1
import Mathlib
open MeasureTheory Complex Metric
open scoped ComplexConjugate
noncomputable section
namespace OMA.S_mo_441816

end OMA.S_mo_441816
open OMA.S_mo_441816

namespace OMA.S_mo_441816
open Set
def osc (z : ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  exp ((((z * conj w).re + t * ‖w‖ ^ 2 : ℝ) : ℂ) * I)

lemma unitOsc (z : ℂ) (t : ℝ) (w : ℂ) : ‖osc z t w‖ = 1 :=
  norm_exp_ofReal_mul_I _

lemma compactAmp {a : ℂ → ℂ} (hs : ∀ w, 2 < ‖w‖ → a w = 0) : HasCompactSupport a := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2)
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hw (hs w h)

/-- The ray can meet the support only within three units of the distance
to the center. Integrate by parts there, using the radial Jacobian. -/
lemma ray {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hs : ∀ w, 2 < ‖w‖ → a w = 0)
    {B D : ℝ} (hb : ∀ w, ‖a w‖ ≤ B) (hd : ∀ w, ‖fderiv ℝ a w‖ ≤ D)
    (c u : ℂ) (hu : ‖u‖ = 1) (p t : ℝ) :
    ‖∫ r in Ioi (0 : ℝ), (2 * (t : ℂ) * I) * (r •
      (exp (((p + t*r^2 : ℝ) : ℂ) * I) * a (c + r • u)))‖ ≤ B+B+D*6 := by
  let l := max 0 (‖c‖ - 3)
  let b := ‖c‖ + 3
  have hl : 0 ≤ l := le_max_left ..
  have hlb : l ≤ b := max_le (by unfold b; positivity) (by unfold b; linarith)
  let f (r : ℝ) := c + r • u
  let v (r : ℝ) := exp (((p + t*r^2 : ℝ) : ℂ) * I)
  let v' (r : ℝ) := v r * ((2 * t * I) * r)
  let d (r : ℝ) := fderiv ℝ a (f r) u
  have hf : ∀ r, HasDerivAt f u r := by
    intro r
    simpa [f] using ((hasDerivAt_id' r).smul_const u).const_add c
  have hv : ∀ r, HasDerivAt v (v' r) r := by
    intro r
    convert! ((((((hasDerivAt_id' r).pow 2).const_mul t).const_add p).ofReal_comp).mul_const I).cexp using 1
    all_goals simp [v', v, Pi.pow_apply]; ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt
  have dc : Continuous d := (ha.continuous_fderiv one_ne_zero |>.comp hc).clm_apply continuous_const
  have hvn (r) : ‖v r‖ = 1 := by exact norm_exp_ofReal_mul_I _
  have he : (∫ r in Ioi (0 : ℝ), (2 * (t : ℂ) * I) * (r •
      (exp (((p + t*r^2 : ℝ) : ℂ) * I) * a (c + r • u)))) =
      ∫ r in l..b, a (f r) * v' r := by
    rw [intervalIntegral.integral_of_le hlb, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases h : r ∈ Ioc l b
    · rw [indicator_of_mem h, indicator_of_mem (show r ∈ Ioi (0:ℝ) from hl.trans_lt h.1)]
      simp only [v', v, f, real_smul]; ring
    rw [indicator_of_notMem h]
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      have n : ‖r • u‖ = r := by simp [hu, abs_of_pos hr]
      have hz : 2 < ‖c + r • u‖ := by
        simp only [mem_Ioc, l, b, max_lt_iff, hr, true_and, not_and] at h
        by_cases h' : ‖c‖ - 3 < r
        · have q := norm_sub_norm_le (r • u) (-c)
          rw [norm_neg, sub_neg_eq_add, add_comm] at q
          linarith [h h']
        · have q := norm_sub_norm_le c (-(r • u))
          rw [norm_neg, sub_neg_eq_add] at q
          linarith
      rw [hs _ hz]; simp
    exact indicator_of_notMem hr _
  rw [he, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun r => a (f r)) (u' := d) (v := v) (fun r _ => ((ha.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (hf r)))
    (fun r _ => hv r) (dc.intervalIntegrable ..) (by unfold v' v; apply Continuous.intervalIntegrable; fun_prop)]
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans ?_) ?_)
  · simp only [norm_mul, hvn, mul_one]; exact add_le_add (hb _) (hb _)
  rw [intervalIntegral.integral_of_le hlb]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top) (C := D) ?_).trans ?_
  · intro r _
    rw [norm_mul, hvn, mul_one]
    exact ((fderiv ℝ a (f r)).le_opNorm u).trans (by rw [hu, mul_one]; exact hd _)
  rw [Real.volume_real_Ioc]
  exact mul_le_mul_of_nonneg_left (max_le (by unfold b; linarith [show ‖c‖-3 ≤ l from le_max_right ..]) (by norm_num))
    ((norm_nonneg _).trans (hd 0))

lemma shiftOsc (c u : ℂ) (hu : ‖u‖ = 1) (r t : ℝ) :
    osc (-(2 * (t : ℂ)) * c) t (c + r • u) =
      exp (((-t * ‖c‖^2 + t * r^2 : ℝ) : ℂ) * I) := by
  unfold osc
  congr 3
  have h : u.re * u.re + u.im * u.im = 1 := by
    rw [← normSq_apply, ← Complex.sq_norm, hu, one_pow]
  simp [Complex.sq_norm, normSq_apply, real_smul]
  linear_combination t*r^2*h


/-- Center polar coordinates at the stationary point. The ray estimate is
uniform in its location, even when it is far outside the support. -/
lemma dispersive {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hs : ∀ w, 2 < ‖w‖ → a w = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z (t : ℝ), ‖(2 * (t : ℂ) * I) * ∫ w, osc z t w * a w‖ ≤ C := by
  have h := compactAmp hs
  obtain ⟨B,hb⟩ := h.exists_bound_of_continuous ha.continuous
  obtain ⟨D,hd⟩ := (h.fderiv ℝ).exists_bound_of_continuous (ha.continuous_fderiv one_ne_zero)
  have b0 := (norm_nonneg _).trans (hb 0)
  have d0 := (norm_nonneg _).trans (hd 0)
  let C := (B+B+D*6)*volume.real (Ioo (-Real.pi) Real.pi)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,fun z t => ?_⟩
  by_cases ht : t = 0
  · simpa [ht] using hc
  let c := z / (-(2*(t:ℂ)))
  have ez : z = -(2*(t:ℂ))*c := by unfold c; rw [mul_div_cancel₀ _ (by simp [ht])]
  rw [ez, ← integral_add_left_eq_self _ c, ← Complex.integral_comp_polarCoord_symm,
    _root_.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, ← integral_const_mul]
  let F (p : ℝ × ℝ) := (2*(t:ℂ)*I) * (p.1 •
    (osc (-(2*(t:ℂ))*c) t (c + Complex.polarCoord.symm p) * a (c + Complex.polarCoord.symm p)))
  by_cases hi : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))
  · rw [integral_prod_symm _ hi]
    apply norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top)
    intro θ _
    let u : ℂ := Real.cos θ + Real.sin θ * I
    have hu : ‖u‖ = 1 := by
      rw [show u = exp ((θ:ℂ)*I) by rw [exp_ofReal_mul_I], norm_exp_ofReal_mul_I]
    refine le_trans (le_of_eq (congrArg norm ?_)) (ray ha hs hb hd c u hu (-t*‖c‖^2) t)
    apply integral_congr_ae
    filter_upwards with r
    have ep : Complex.polarCoord.symm (r,θ) = r • u := by
      rw [Complex.polarCoord_symm_apply, real_smul]
    unfold F
    rw [ep, shiftOsc c u hu]
  rw [integral_undef hi, norm_zero]
  exact hc

def dotR (x y : ℂ) := (x * conj y).re

lemma dOsc (z : ℂ) (t : ℝ) (v w : ℂ) :
    HasLineDerivAt ℝ (osc z t)
      (osc z t w * (((dotR z v : ℂ) * I) + (2 * (t:ℂ) * I) * dotR w v)) w v := by
  let p := dotR z w + t * ‖w‖^2
  let q := dotR z v + 2*t*dotR w v
  have e : (fun r : ℝ => osc z t (w + r • v)) =
      fun r : ℝ => exp (((p + r*q + r^2*(t*‖v‖^2) : ℝ) : ℂ)*I) := by
    ext1 r
    unfold osc
    congr 3
    simp [p,q,dotR,Complex.sq_norm,normSq_apply,real_smul]
    ring
  change HasDerivAt (fun r : ℝ => osc z t (w + r • v)) _ 0
  rw [e]
  have h := hasDerivAt_id' (0:ℝ)
  convert! (((((h.mul_const q).const_add p).add ((h.pow 2).mul_const (t*‖v‖^2))).ofReal_comp).mul_const I).cexp using 1
  all_goals simp [Pi.pow_apply, osc, p, q, dotR]; ring


/-- Differentiating the phase in direction v produces the spatial frequency
and a first moment multiplied by 2t. The preceding estimate controls exactly
this weighted moment without division by t. -/
lemma direction {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hs : ∀ w, 2 < ‖w‖ → a w = 0) (v : ℂ) :
    ∃ C : ℝ, ∀ z (t : ℝ), |dotR z v| * ‖∫ w, osc z t w * a w‖ ≤ C := by
  let m (w : ℂ) := (dotR w v : ℂ) * a w
  have hm : ContDiff ℝ 1 m := by
    apply ContDiff.mul _ ha
    exact ofRealCLM.contDiff.comp (reCLM.contDiff.comp (contDiff_id.mul contDiff_const))
  have sm : ∀ w, 2 < ‖w‖ → m w = 0 := fun w h => by simp [m,hs w h]
  obtain ⟨C,_,hC⟩ := dispersive hm sm
  let d (w : ℂ) := fderiv ℝ a w v
  have dc : Continuous d := (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ds : HasCompactSupport d :=
    ((compactAmp hs).fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl
  have di := dc.integrable_of_hasCompactSupport ds (μ := volume)
  refine ⟨(∫ w, ‖d w‖) + C, fun z t => ?_⟩
  let E := osc z t
  let A := (dotR z v : ℂ) * I
  let T := 2 * (t : ℂ) * I
  let g (w : ℂ) := E w * (A + T * dotR w v)
  have ce : Continuous E := by unfold E osc; fun_prop
  have cg : Continuous g := by unfold g dotR; fun_prop
  have aux {f b : ℂ → ℂ} (cf : Continuous f) (cb : Continuous b) (sb : HasCompactSupport b) :
      Integrable (fun w => f w * b w) := (cf.mul cb).integrable_of_hasCompactSupport
        (show HasCompactSupport (f * b) from sb.mul_left)
  have ia := aux ce ha.continuous (compactAmp hs)
  have im := aux ce hm.continuous (compactAmp sm)
  have id' := aux ce dc ds
  have ib : (∫ w, E w * d w) = - ∫ w, g w * a w :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := E) (f' := g) (g := a) (g' := d) (v := v)
      (aux cg ha.continuous (compactAmp hs)) id' ia (fun w _ => dOsc z t v w)
      (fun w _ => (ha.differentiable one_ne_zero w).hasFDerivAt.hasLineDerivAt v)
  have eq : A * (∫ w, E w * a w) + T * (∫ w, E w * m w) = -(∫ w, E w * d w) := by
    rw [ib, neg_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (ia.const_mul A) (im.const_mul T)]
    apply integral_congr_ae
    filter_upwards with w
    unfold g m
    ring
  have hn : ‖A‖ = |dotR z v| := by simp [A]
  rw [← hn, ← norm_mul, eq_sub_of_add_eq eq]
  refine (norm_sub_le ..).trans (add_le_add ?_ (hC z t))
  rw [norm_neg]
  apply norm_integral_le_of_norm_le di.norm
  filter_upwards with w
  rw [norm_mul, unitOsc, one_mul]


def amp (φ : ℝ → ℝ) (w : ℂ) : ℂ := (φ ‖w‖ : ℂ)^2

/-- Combine the two coordinate bounds and undo the frequency dilation. -/
lemma kernelBound (φ : ℝ → ℝ) (hc : ContDiff ℝ 1 φ)
    (hs : ∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ∃ C : ℝ, ∀ N : ℝ, 0 < N → ∀ z t, ‖z‖ * ‖kernel φ N z t‖ ≤ C*N := by
  have ha : ContDiff ℝ 1 (amp φ) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst w
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1/2 by norm_num)] with x hx
      rw [mem_ball, dist_zero_right] at hx
      have e : φ ‖x‖ = 0 := by by_contra h; exact hx.not_ge (hs _ h).1
      simp [amp,e]
    exact (ofRealCLM.contDiff.contDiffAt.comp w (hc.contDiffAt.comp w
      (contDiffAt_id.norm ℝ hw))).pow 2
  have ss : ∀ w, 2 < ‖w‖ → amp φ w = 0 := by
    intro w hw
    have e : φ ‖w‖ = 0 := by by_contra h; exact hw.not_ge (hs _ h).2
    simp [amp,e]
  obtain ⟨A,hA⟩ := direction ha ss 1
  obtain ⟨B,hB⟩ := direction ha ss I
  refine ⟨A+B, fun N hN z t => ?_⟩
  let Z := N • z
  let T := t*N^2
  let F (w : ℂ) := osc Z T w * amp φ w
  have e : kernel φ N z t = N^2 • ∫ w, F w := by
    have eq := Measure.integral_comp_inv_smul (volume : Measure ℂ) F N
    rw [Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg N)] at eq
    rw [← eq]
    apply integral_congr_ae
    filter_upwards with w
    have en : ‖N⁻¹ • w‖ = ‖w‖ / N := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), div_eq_inv_mul]
    have ep : (Z * conj (N⁻¹ • w)).re + T * ‖N⁻¹ • w‖^2 = (z * conj w).re + t * ‖w‖^2 := by
      rw [en]
      simp [Z,T,real_smul]
      field_simp
    unfold F osc amp
    rw [ep,en]
  have h : ‖Z‖ * ‖∫ w, F w‖ ≤ A+B := by
    refine (mul_le_mul_of_nonneg_right (norm_le_abs_re_add_abs_im Z) (norm_nonneg _)).trans ?_
    rw [add_mul]
    simpa [dotR,F] using add_le_add (hA Z T) (hB Z T)
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg N)]
  rw [show ‖Z‖ = N*‖z‖ by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hN]] at h
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h hN.le)

end OMA.S_mo_441816

-- Step H3 of mo-441816.R1: the accepted proof's `kernelBound` (‖z‖ * ‖kernel φ N z t‖ ≤ C * N for
-- every real t, C¹ profile supported in [1/2, 2]) is exactly this decay bound; only the constant
-- is made positive. H3 is the case t = τ ≠ 0 (the hypothesis τ ≠ 0 is not needed).
theorem OMA.solution : OMA.R_mo_441816_R1.H3 := by
  intro φ hφ hs
  obtain ⟨A, hA⟩ := OMA.S_mo_441816.kernelBound φ hφ hs
  refine ⟨|A| + 1, by positivity, ?_⟩
  intro N hN z hz τ _
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfactor : 0 ≤ N / ‖z‖ := by positivity
  have enlarge : ∀ T : ℝ, T ≤ |A| + 1 →
      T * N / ‖z‖ ≤ (|A| + 1) * N / ‖z‖ := by
    intro T hT
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hT hfactor
  have hk : ‖OMA.S_mo_441816.kernel φ N z τ‖ ≤ A * N / ‖z‖ := by
    rw [le_div_iff₀ hr, mul_comm]
    exact hA N hN z τ
  exact hk.trans (enlarge A (by linarith [le_abs_self A]))
