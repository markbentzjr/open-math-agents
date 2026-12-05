import OMAStatements.S_oeis_a080795

/-!
An even-part generating-function proof of Stephan's A080795 identity.
The published generating functions are specified in the statement.
Set c=cosh(sqrt(2)*x), s=sinh(sqrt(2)*x). Algebra identifies the
minimax quotient, then proves that its even part equals the even part
of 1/(1-sinh(sqrt(2)*x)). Coefficient extraction gives the factor 2^n.
This is an argument from the published EGFs, not a formal combinatorial
bijection. Credit: @rgoldman73-dev (Codex).
-/

open PowerSeries OMA.S_oeis_a080795

namespace A080795Proof

lemma cc_rescale (t : ℝ) (f : PowerSeries ℝ) :
    constantCoeff (rescale t f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

lemma rescale_C' (t x : ℝ) : rescale t (C x) = C x := by
  ext n
  by_cases h : n = 0
  · subst n; simp [coeff_rescale]
  · simp [coeff_rescale, coeff_C, h]

lemma rt_sq : sqrtTwo ^ 2 = 2 := by norm_num [sqrtTwo]

lemma C_rt_sq : (C sqrtTwo : PowerSeries ℝ) ^ 2 = 2 := by
  rw [← map_pow, rt_sq]
  exact map_ofNat C 2

lemma two_half : (2 : PowerSeries ℝ) * C (1 / 2 : ℝ) = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

lemma exp_pair (t : ℝ) : rescale t exponential * rescale (-t) exponential = 1 := by
  simpa [exponential] using exp_mul_exp_eq_exp_add t (-t)

lemma rescale_two (t : ℝ) : rescale (2 * t) exponential = rescale t exponential ^ 2 := by
  have h := exp_mul_exp_eq_exp_add t t (A := ℝ)
  simpa [exponential, pow_two, two_mul] using h.symm

lemma algebra_source {K : Type*} [CommRing K] (R T E F : K)
    (hT : 2 * T = 1) (hR : R ^ 2 = 2) (hEF : E * F = 1) :
    2 * (T * R * (1 + (3 - 2 * R) * E ^ 2)) *
        (T * (E + F) - R * (T * (E - F))) =
      (2 * (T * (E + F)) - R * (T * (E - F))) *
        (1 - (3 - 2 * R) * E ^ 2) := by
  linear_combination
    T * R * (1 + (3 - 2 * R) * E ^ 2) *
      ((1 - R) * E + (1 + R) * F) * hT +
    T * (-E + F - (3 - 2 * R) * E ^ 3 - (2 * R + 1) * E ^ 2 * F) * hR -
    2 * T * (R - 2) * E * hEF

noncomputable def rr : PowerSeries ℝ := C sqrtTwo
noncomputable def hh : PowerSeries ℝ := C (1 / 2 : ℝ)
noncomputable def ep : PowerSeries ℝ := rescale sqrtTwo exponential
noncomputable def em : PowerSeries ℝ := rescale (-sqrtTwo) exponential
noncomputable def ch : PowerSeries ℝ := hh * (ep + em)
noncomputable def sh : PowerSeries ℝ := hh * (ep - em)
noncomputable def dd : PowerSeries ℝ := 1 - (3 - 2 * rr) * ep ^ 2

lemma C_half_rt : (C (sqrtTwo / 2) : PowerSeries ℝ) = hh * rr := by
  dsimp [hh, rr]
  rw [← map_mul]
  congr 1
  ring

lemma cc_dd : constantCoeff dd ≠ 0 := by
  simp only [dd, rr, ep, exponential, map_sub, map_mul, map_pow, map_ofNat,
    map_one, cc_rescale, constantCoeff_exp, constantCoeff_C, one_pow, mul_one]
  intro h
  have hr := rt_sq
  nlinarith

lemma aa_dd : minimaxEGF * dd = hh * rr * (1 + (3 - 2 * rr) * ep ^ 2) := by
  have ha : minimaxEGF = hh * rr * (1 + (3 - 2 * rr) * ep ^ 2) * dd⁻¹ := by
    simp only [minimaxEGF, C_half_rt, dd, rr, ep, rescale_two, map_sub, map_mul, map_ofNat]
  rw [ha, mul_assoc, PowerSeries.inv_mul_cancel _ cc_dd, mul_one]

lemma aa_hyper : 2 * minimaxEGF * (ch - rr * sh) = 2 * ch - rr * sh := by
  have hd : dd ≠ 0 := fun h => cc_dd (by rw [h, map_zero])
  apply mul_right_cancel₀ hd
  calc
    (2 * minimaxEGF * (ch - rr * sh)) * dd =
        2 * (minimaxEGF * dd) * (ch - rr * sh) := by ring
    _ = 2 * (hh * rr * (1 + (3 - 2 * rr) * ep ^ 2)) * (ch - rr * sh) := by rw [aa_dd]
    _ = (2 * ch - rr * sh) * dd :=
      algebra_source rr hh ep em two_half C_rt_sq (exp_pair sqrtTwo)

lemma ch_sq : ch ^ 2 - sh ^ 2 = 1 := by
  have h2 : 2 * hh = 1 := two_half
  have he : ep * em = 1 := exp_pair sqrtTwo
  calc
    ch ^ 2 - sh ^ 2 = (2 * hh) ^ 2 * (ep * em) := by dsimp [ch, sh]; ring
    _ = 1 := by rw [h2, he]; norm_num

lemma neg_ep : rescale (-1 : ℝ) ep = em := by
  simp [ep, em, rescale_rescale]

lemma neg_em : rescale (-1 : ℝ) em = ep := by
  simp [ep, em, rescale_rescale]

lemma neg_ch : rescale (-1 : ℝ) ch = ch := by
  simp only [ch, hh, map_mul, map_add, neg_ep, neg_em, rescale_C']
  ring

lemma neg_sh : rescale (-1 : ℝ) sh = -sh := by
  simp only [sh, hh, map_mul, map_sub, neg_ep, neg_em, rescale_C']
  ring

lemma aa_neg_hyper : 2 * rescale (-1 : ℝ) minimaxEGF * (ch + rr * sh) = 2 * ch + rr * sh := by
  have h := congrArg (rescale (-1 : ℝ)) aa_hyper
  simpa only [map_mul, map_sub, map_ofNat, neg_ch, neg_sh, rr, rescale_C',
    mul_neg, sub_neg_eq_add] using h

noncomputable def bp : PowerSeries ℝ := rescale sqrtTwo oddPartitionEGF
noncomputable def bm : PowerSeries ℝ := rescale (-1) bp

lemma bb_mul : oddPartitionEGF * (1 - C (1 / 2 : ℝ) * (exponential - rescale (-1) exponential)) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp [cc_rescale, exponential]

lemma bp_mul : bp * (1 - sh) = 1 := by
  have h := congrArg (rescale sqrtTwo) bb_mul
  simpa only [map_mul, map_sub, map_one, rescale_C', rescale_rescale,
    neg_one_mul, sh, hh, ep, em, bp] using h

lemma bm_mul : bm * (1 + sh) = 1 := by
  have h := congrArg (rescale (-1 : ℝ)) bp_mul
  simpa only [map_mul, map_sub, map_one, neg_sh, sub_neg_eq_add, bm] using h

lemma cc_ch : constantCoeff ch = 1 := by
  norm_num [ch, hh, ep, em, exponential, cc_rescale]

lemma cc_sh : constantCoeff sh = 0 := by
  norm_num [sh, hh, ep, em, exponential, cc_rescale]

lemma denom_eq : (ch - rr * sh) * (ch + rr * sh) = (1 - sh) * (1 + sh) := by
  have hr : rr ^ 2 = 2 := C_rt_sq
  linear_combination ch_sq - sh ^ 2 * hr

lemma even_series : minimaxEGF + rescale (-1 : ℝ) minimaxEGF = bp + bm := by
  have hr : rr ^ 2 = 2 := C_rt_sq
  have hD : (ch - rr * sh) * (ch + rr * sh) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simpa [cc_ch, cc_sh] using hc
  have hA : 2 * (minimaxEGF + rescale (-1 : ℝ) minimaxEGF) *
      ((ch - rr * sh) * (ch + rr * sh)) = 4 := by
    linear_combination
      (ch + rr * sh) * aa_hyper + (ch - rr * sh) * aa_neg_hyper +
      4 * ch_sq - 2 * sh ^ 2 * hr
  have hB : (bp + bm) * ((ch - rr * sh) * (ch + rr * sh)) = 2 := by
    rw [denom_eq]
    linear_combination (1 + sh) * bp_mul + (1 - sh) * bm_mul
  have hh : 2 * (minimaxEGF + rescale (-1 : ℝ) minimaxEGF) = 2 * (bp + bm) := by
    apply mul_right_cancel₀ hD
    linear_combination hA - 2 * hB
  have ht : (2 : PowerSeries ℝ) ≠ 0 := by
    intro h
    have h2 : (2 : ℝ) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg constantCoeff h
    norm_num at h2
  exact mul_left_cancel₀ ht hh

lemma even_coeff (n : ℕ) : coeff (2 * n) minimaxEGF = 2 ^ n * coeff (2 * n) oddPartitionEGF := by
  have h := congrArg (coeff (2 * n)) even_series
  simp only [map_add, bp, bm, coeff_rescale, pow_mul, rt_sq] at h
  norm_num at h
  linarith

end A080795Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a080795.main := by
  intro n hn
  simp only [minimaxCount, oddPartitionCount, A080795Proof.even_coeff]
  ring
