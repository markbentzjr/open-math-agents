import OMAReductions.R_mo_321067_R1
import Mathlib
-- Crux. For every a : ℝ with 0 < a and every x y : ℂ,
-- derivativeCommutator a x y = (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y.

open Complex MeasureTheory
open scoped InnerProductSpace ENNReal Topology

open OMA.S_mo_321067

noncomputable section

private theorem wz (x : ℂ) : wedge 0 x = 0 := by simp [wedge]
private theorem coord_sub (j : Fin 2) (x y : ℂ) :
    coord j (x-y) = coord j x - coord j y := by
  unfold coord
  split <;> simp

private theorem cont_coord (j : Fin 2) : Continuous (coord j) := by
  unfold coord
  split <;> fun_prop

private theorem cont_kernel (a : ℝ) :
    Continuous (fun p : ℂ × ℂ => kernel a p.1 p.2) := by
  unfold kernel wedge
  fun_prop

private theorem cont_derivative (a : ℝ) (j : Fin 2) :
    Continuous (fun p : ℂ × ℂ => derivative a j p.1 p.2) := by
  unfold derivative
  have h₁ := (cont_coord j).comp (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
  have h₂ := (cont_coord j).comp (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))
  change Continuous (fun p : ℂ × ℂ => coord j p.1) at h₁
  change Continuous (fun p : ℂ × ℂ => coord j p.2) at h₂
  have h := cont_kernel a
  exact ((continuous_const.mul (continuous_ofReal.comp (h₁.sub h₂))).mul h)

private theorem kMag (a : ℝ) : kernel a = magneticKernel a (kernel a 0) := by
  funext x y
  simp only [kernel, magneticKernel, zero_sub, norm_neg, norm_sub_rev y x, wz, ofReal_zero,
    mul_zero, sub_zero, sub_eq_add_neg, neg_zero, Complex.exp_add, Complex.exp_zero, mul_one]
  ring

private theorem ktrans (a : ℝ) (o x y : ℂ) :
    kernel a (o+x) (o+y) =
      exp (-I * (a : ℂ) * (wedge o (y-x) : ℂ)) * kernel a x y := by
  have h : wedge (o+x) (o+y) = wedge o (y-x) + wedge x y := by
    simp [wedge, mul_sub, add_mul, mul_add]
    ring
  rw [kernel, kernel, h, show o+x-(o+y) = x-y by abel]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private theorem dtrans (a : ℝ) (j : Fin 2) (o x y : ℂ) :
    derivative a j (o+x) (o+y) =
      exp (-I * (a : ℂ) * (wedge o (y-x) : ℂ)) * derivative a j x y := by
  have h : coord j (o+x) - coord j (o+y) = coord j x - coord j y := by
    unfold coord
    split <;> simp
  simp only [derivative, h, ktrans]
  ring

private theorem phase_mul (a : ℝ) (o x y z : ℂ) :
    exp (-I * (a : ℂ) * (wedge o (y-x) : ℂ)) *
      exp (-I * (a : ℂ) * (wedge o (z-y) : ℂ)) =
    exp (-I * (a : ℂ) * (wedge o (z-x) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast [wedge]
  simp only [wedge, sub_re, sub_im]
  push_cast
  ring

private theorem prodDeriv (a : ℝ) (x y w : ℂ) :
    derivative a 0 x y * derivative a 1 y w -
      derivative a 1 x y * derivative a 0 y w =
    -(wedge (x-y) (y-w) : ℂ) * (kernel a x y * kernel a y w) := by
  simp [derivative, coord, wedge, Complex.sub_re, Complex.sub_im]
  push_cast
  linear_combination
    ((x.re : ℂ) - y.re) * ((y.im : ℂ) - w.im) * kernel a x y * kernel a y w * Complex.I_sq -
    ((x.im : ℂ) - y.im) * ((y.re : ℂ) - w.re) * kernel a x y * kernel a y w * Complex.I_sq

private theorem realCast_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
  (hasDerivAt_id ((t : ℝ) : ℂ)).comp_ofReal (z := t)

private theorem gaussInt {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => Real.exp (-b * ‖z‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  simpa [Complex.norm_exp, Complex.mul_re, ← ofReal_pow] using h

private theorem polyGauss {b r : ℝ} (hb : 0 < b) :
    (1+r^2) * Real.exp (-(2*b) * r^2) ≤ (1+b⁻¹) * Real.exp (-b * r^2) := by
  have h₁ : 1 ≤ Real.exp (b*r^2) := Real.one_le_exp (by positivity)
  have h₂ : r^2 ≤ b⁻¹ * Real.exp (b*r^2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hb]
    linarith [Real.add_one_le_exp (b*r^2)]
  calc
    _ ≤ ((1+b⁻¹) * Real.exp (b*r^2)) * Real.exp (-(2*b) * r^2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

private theorem polyGaussInt {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => (1+‖z‖^2) * Real.exp (-b * ‖z‖^2)) := by
  apply ((gaussInt (show 0 < b/2 by positivity)).const_mul (1+(b/2)⁻¹)).mono'
    (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [show 2*(b/2) = b by ring] using
    (polyGauss (b := b/2) (r := ‖z‖) (by positivity))

private theorem gaussMomentFourier {a : ℝ} (ha : 0 < a) (d : ℂ) :
    (∫ u : ℂ, (⟪d,u⟫_ℝ : ℂ) *
      exp (-(a : ℂ) * ‖u‖^2 + I * (-a : ℝ) * ⟪d,u⟫_ℝ)) =
    (-I * (‖d‖^2 : ℝ) / 2) * ((Real.pi : ℂ) / a) *
      exp (-(a : ℂ) * (‖d‖^2 : ℝ) / 4) := by
  let F (t : ℝ) (u : ℂ) : ℂ :=
    exp (-(a : ℂ) * ‖u‖^2 + I * (t : ℂ) * ⟪d,u⟫_ℝ)
  let F' (t : ℝ) (u : ℂ) : ℂ := I * ⟪d,u⟫_ℝ * F t u
  have hd (t : ℝ) (u : ℂ) : HasDerivAt (fun s : ℝ => F s u) (F' t u) t := by
    simpa only [F, F', mul_one, mul_comm (exp _)] using
      ((((realCast_deriv t).const_mul I).mul_const (⟪d,u⟫_ℝ : ℂ)).const_add
        (-(a : ℂ) * ‖u‖^2)).cexp
  have hb (t : ℝ) (u : ℂ) :
      ‖F' t u‖ ≤ ‖d‖ * ((1+‖u‖^2) * Real.exp (-a * ‖u‖^2)) := by
    simp only [F', F, norm_mul, norm_I, one_mul, Complex.norm_real,
      Complex.norm_exp, Complex.add_re]
    rw [show (-(a : ℂ) * (‖u‖ : ℂ)^2).re = -a * ‖u‖^2 by
      rw [← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_re]]
    simp only [Complex.mul_re, Complex.mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, one_mul]
    rw [← mul_assoc, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (abs_real_inner_le_norm d u).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖-1)]) (norm_nonneg d))
  have hF : ∀ t, Integrable (F t) := fun t =>
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (a : ℂ)) (by simpa using ha) (I * t) d
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℂ)) (F := F) (F' := F') (s := Set.univ)
    (x₀ := -a) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF t).1) (hF (-a))
    (show AEStronglyMeasurable (F' (-a)) by unfold F' F; fun_prop)
    (Filter.Eventually.of_forall fun u t _ => hb t u)
    ((polyGaussInt ha).const_mul ‖d‖)
    (Filter.Eventually.of_forall fun u t _ => hd t u)).2
  let k : ℂ := -(‖d‖^2 : ℝ) / (4 * (a : ℂ))
  have hform (t : ℝ) : (∫ u, F t u) =
      ((Real.pi : ℂ) / a) * exp ((t : ℂ) * t * k) := by
    rw [show (∫ u, F t u) =
      (Real.pi / (a : ℂ)) ^ (Module.finrank ℝ ℂ / 2 : ℂ) *
        exp ((I * (t : ℂ))^2 * ‖d‖^2 / (4 * (a : ℂ))) from
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (by simpa using ha) (I * t) d]
    rw [Complex.finrank_real_complex, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num,
      Complex.cpow_one]
    congr 2
    simp only [k, mul_pow, Complex.I_sq, ← ofReal_pow]
    push_cast
    ring
  have hclosed := ((((realCast_deriv (-a)).mul (realCast_deriv (-a))).mul_const k).cexp).const_mul
    ((Real.pi : ℂ) / a)
  simp_rw [hform] at hdiff
  have hval := hdiff.unique hclosed
  simp only [F', mul_assoc, integral_const_mul] at hval
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hk : ((-a : ℝ) : ℂ) * ((-a : ℝ) : ℂ) * k =
      -(a : ℂ) * (‖d‖^2 : ℝ) / 4 := by
    dsimp [k]
    push_cast
    field_simp
  have hk' : (1 * ((-a : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * 1) * k =
      (‖d‖^2 : ℝ) / (2 : ℂ) := by
    dsimp [k]
    push_cast
    field_simp
    <;> ring
  apply mul_left_cancel₀ Complex.I_ne_zero
  convert hval using 1
  simp only [Pi.mul_apply]
  rw [hk, hk']
  push_cast
  linear_combination
    -(‖d‖ : ℂ)^2 / 2 * ((Real.pi : ℂ) / a) *
      exp (-(a : ℂ) * (‖d‖ : ℂ)^2 / 4) * Complex.I_sq

private theorem norm_kernel {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    ‖kernel a x y‖ = (a / Real.pi) * Real.exp (-(a/2) * ‖x-y‖^2) := by
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ha Real.pi_pos),
    Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, ← ofReal_pow]

private theorem abs_coord (j : Fin 2) (z : ℂ) : |coord j z| ≤ ‖z‖ := by
  unfold coord
  split
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private def massBound (a : ℝ) : ℝ := (a/Real.pi) * (1+(a/4)⁻¹)
private def majorant (a : ℝ) (z : ℂ) : ℝ :=
  massBound a * Real.exp (-(a/4) * ‖z‖^2)

private theorem massBound_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ massBound a := by
  unfold massBound
  positivity

private theorem majorantInt {a : ℝ} (ha : 0 < a) : Integrable (majorant a) :=
  (gaussInt (show 0 < a/4 by positivity)).const_mul _

private theorem majorantBound {a : ℝ} (ha : 0 < a) (z : ℂ) :
    majorant a z ≤ massBound a := by
  unfold majorant
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ a/4 by positivity))
      (sq_nonneg ‖z‖))) (massBound_nonneg ha)

private theorem majorize {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    (1+‖x-y‖^2) * ‖kernel a x y‖ ≤ majorant a (x-y) := by
  rw [norm_kernel ha, majorant, massBound]
  rw [mul_left_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg ha.le Real.pi_pos.le)
  simpa only [show 2*(a/4) = a/2 by ring] using
    (polyGauss (b := a/4) (r := ‖x-y‖) (by positivity))

private theorem derivativeBound {a : ℝ} (ha : 0 < a) (j : Fin 2) (x y : ℂ) :
    ‖derivative a j x y‖ ≤ majorant a (x-y) := by
  simp only [derivative, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, ← coord_sub]
  apply le_trans _ (majorize ha x y)
  gcongr
  exact (abs_coord j (x-y)).trans (by nlinarith [sq_nonneg (‖x-y‖-1)])

private theorem intRight {a : ℝ} (ha : 0 < a) {k : ℂ → ℂ → ℂ}
    (hk : Continuous (fun p : ℂ × ℂ => k p.1 p.2))
    (hb : ∀ x y, ‖k x y‖ ≤ majorant a (x-y)) (x : ℂ) :
    Integrable (k x) := by
  have h : Integrable (fun y => majorant a (x-y)) := by
    simpa [sub_eq_add_neg, add_comm] using ((majorantInt ha).comp_add_right x).comp_neg
  exact h.mono' (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (hb x))

private theorem boundedMulInt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) : Integrable (fun x => f x * g x) μ := by
  refine (hf.norm.const_mul B).mono' (hf.1.mul hg) ?_
  filter_upwards with x
  rw [norm_mul, mul_comm B]
  gcongr
  exact hB x

private theorem derivProdInt {a : ℝ} (ha : 0 < a) (j k : Fin 2) (x w : ℂ) :
    Integrable (fun z : ℂ => derivative a j x z * derivative a k z w) :=
  boundedMulInt (intRight ha (cont_derivative a j) (derivativeBound ha j) x)
    ((cont_derivative a k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (fun z => (derivativeBound ha k z w).trans (majorantBound ha _))

private theorem commIntForm {a : ℝ} (ha : 0 < a) (x w : ℂ) :
    derivativeCommutator a x w = ∫ z : ℂ,
      (derivative a 0 x z * derivative a 1 z w - derivative a 1 x z * derivative a 0 z w) := by
  unfold derivativeCommutator kernelProduct
  exact (integral_sub (derivProdInt ha 0 1 x w) (derivProdInt ha 1 0 x w)).symm

private theorem commTrans {a : ℝ} (ha : 0 < a) (o x w : ℂ) :
    derivativeCommutator a (o+x) (o+w) =
      exp (-I * (a : ℂ) * (wedge o (w-x) : ℂ)) * derivativeCommutator a x w := by
  rw [commIntForm ha, commIntForm ha, ← integral_const_mul]
  conv_lhs =>
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℂ)) _ o]
  apply integral_congr_ae
  filter_upwards with z
  rw [add_comm z o]
  simp only [dtrans]
  rw [show ∀ c d x y z w : ℂ, c*x*(d*y)-c*z*(d*w) = (c*d)*(x*y-z*w)
    by intros; ring, phase_mul]

private theorem commProfile {a : ℝ} (ha : 0 < a) (w : ℂ) :
    derivativeCommutator a 0 w = (I / 2) * (‖w‖^2 : ℝ) * kernel a 0 w := by
  let m : ℂ := (1/2 : ℂ) * w
  let d : ℂ := -I*w
  have hinner (u : ℂ) : ⟪d,u⟫_ℝ = wedge u w := by
    simp [d, wedge, Complex.mul_re, Complex.mul_im] <;> ring
  have hdn : ‖d‖ = ‖w‖ := by simp [d, norm_mul]
  have hmid (u : ℂ) : ‖u+m‖^2 + ‖u+m-w‖^2 = 2*‖u‖^2 + ‖w‖^2/2 := by
    simp [m, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      ← Complex.ofReal_div] <;> ring
  have hw (u : ℂ) : wedge (0-(u+m)) (u+m-w) = wedge u w := by
    dsimp [m]
    simp [wedge, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_div] <;> ring
  have hwp (u : ℂ) : wedge (u+m) w = wedge u w := by
    dsimp [m]
    simp [wedge, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_div] <;> ring
  rw [commIntForm ha, ← integral_add_right_eq_self (μ := (volume : Measure ℂ)) _ m]
  simp_rw [prodDeriv, hw]
  have hp (u : ℂ) :
      kernel a 0 (u+m) * kernel a (u+m) w =
        (((a/Real.pi : ℝ) : ℂ)^2 * exp (-(a : ℂ) * (‖w‖^2 : ℝ) / 4)) *
        exp (-(a : ℂ) * ‖u‖^2 + I * (-a : ℝ) * ⟪d,u⟫_ℝ) := by
    simp only [kernel, wz, ofReal_zero, mul_zero, sub_zero, zero_sub, norm_neg, hwp]
    rw [mul_mul_mul_comm, ← pow_two, mul_assoc (_^2), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    have hmid' := congrArg (fun r : ℝ => (r : ℂ)) (hmid u)
    push_cast at hmid'
    rw [hinner]
    linear_combination -(a : ℂ) / 2 * hmid'
  have hEq (u : ℂ) :
      -(wedge u w : ℂ) * (kernel a 0 (u+m) * kernel a (u+m) w) =
        -(((a/Real.pi : ℝ) : ℂ)^2 * exp (-(a : ℂ) * (‖w‖^2 : ℝ) / 4)) *
          ((⟪d,u⟫_ℝ : ℂ) * exp (-(a : ℂ) * ‖u‖^2 + I * (-a : ℝ) * ⟪d,u⟫_ℝ)) := by
    rw [hp, hinner]
    ring
  simp_rw [hEq]
  rw [integral_const_mul, gaussMomentFourier ha d, hdn, kernel]
  simp only [wz, ofReal_zero, mul_zero, sub_zero, zero_sub, norm_neg]
  push_cast
  have he : exp (-(a : ℂ) * (‖w‖ : ℂ)^2 / 4) *
      exp (-(a : ℂ) * (‖w‖ : ℂ)^2 / 4) =
      exp (-(a / 2 : ℂ) * (‖w‖ : ℂ)^2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show ∀ c e q v : ℂ, - (c * e) * (q * v * e) = -(c*q*v)*(e*e) by intros; ring, he]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  <;> ring

private theorem commFormula {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    derivativeCommutator a x y = (I / 2) * (‖x-y‖^2 : ℝ) * kernel a x y := by
  have h := commTrans ha x 0 (y-x)
  rw [add_zero, show x+(y-x)=y by abel, sub_zero, commProfile ha] at h
  have hw : wedge x (y-x) = wedge x y := by simp [wedge]; ring
  rw [h, congrFun (congrFun (kMag a) x) y, magneticKernel, norm_sub_rev x y, hw]
  ring

theorem OMA.solution : OMA.R_mo_321067_R1.H1 := fun a ha x y => commFormula ha x y
