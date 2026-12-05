import OMAStatements.S_mo_239447

/-!
Proof. Let θ be the standard smooth transition function (0 on x ≤ 0, 1 on x ≥ 1), and put
b(t) = θ(3t - 2), c(t) = θ(1 - 3t), r(t) = e^t + b(t) j + c(t) k and h(w) = 1 + w i. Then

  S(t, w) = (e^t, e^t w, b + c w, c - b w),   T(t, w) = (e^t, e^t w, b - c w, c + b w).

Both surfaces are regular: the first two coordinates already have Jacobian e^{2t}.

A direct computation gives F^S - F^T = 2 (c b' - b c'). For t < 1/2 the function b vanishes near
t, and for t ≥ 1/2 the function c vanishes near t. So c b' = b c' = 0 everywhere and F^S = F^T.

There is no ambient isometry L with L(S(t, w)) = T(t, w): S(0, 0) = T(0, 0) = (1, 0, 0, 1), while
S(1, 1) = (e, e, 1, -1) and T(1, 1) = (e, e, 1, 1). The squared distances from the common point
differ by 4, and an isometry preserves distances.
-/

open OMA.S_mo_239447

/-- `b t = θ(3t - 2)`: zero for `t ≤ 2/3`, one for `t ≥ 1`. -/
noncomputable def bb (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 2)

/-- `c t = θ(1 - 3t)`: zero for `t ≥ 1/3`, one for `t ≤ 0`. -/
noncomputable def cc (t : ℝ) : ℝ := Real.smoothTransition (1 - 3 * t)

/-- The curve `r(t) = e^t + b(t) j + c(t) k`. -/
noncomputable def rr (t : ℝ) : Quaternion ℝ := ⟨Real.exp t, 0, bb t, cc t⟩

/-- The curve `h(w) = 1 + w i`. -/
def hh (w : ℝ) : Quaternion ℝ := ⟨1, w, 0, 0⟩

theorem S_coords (t w : ℝ) : coords (rr t * hh w) =
    WithLp.toLp 2 ![Real.exp t, Real.exp t * w, bb t + cc t * w, cc t - bb t * w] := by
  have h1 : (rr t * hh w).re = Real.exp t := by
    rw [Quaternion.re_mul]; simp only [rr, hh]; ring
  have h2 : (rr t * hh w).imI = Real.exp t * w := by
    rw [Quaternion.imI_mul]; simp only [rr, hh]; ring
  have h3 : (rr t * hh w).imJ = bb t + cc t * w := by
    rw [Quaternion.imJ_mul]; simp only [rr, hh]; ring
  have h4 : (rr t * hh w).imK = cc t - bb t * w := by
    rw [Quaternion.imK_mul]; simp only [rr, hh]; ring
  unfold coords
  rw [h1, h2, h3, h4]

theorem T_coords (t w : ℝ) : coords (hh w * rr t) =
    WithLp.toLp 2 ![Real.exp t, w * Real.exp t, bb t - w * cc t, cc t + w * bb t] := by
  have h1 : (hh w * rr t).re = Real.exp t := by
    rw [Quaternion.re_mul]; simp only [rr, hh]; ring
  have h2 : (hh w * rr t).imI = w * Real.exp t := by
    rw [Quaternion.imI_mul]; simp only [rr, hh]; ring
  have h3 : (hh w * rr t).imJ = bb t - w * cc t := by
    rw [Quaternion.imJ_mul]; simp only [rr, hh]; ring
  have h4 : (hh w * rr t).imK = cc t + w * bb t := by
    rw [Quaternion.imK_mul]; simp only [rr, hh]; ring
  unfold coords
  rw [h1, h2, h3, h4]

theorem bb_contDiff (n : ℕ) : ContDiff ℝ n bb := by
  unfold bb
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cc_contDiff (n : ℕ) : ContDiff ℝ n cc := by
  unfold cc
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem bb_diff (t : ℝ) : DifferentiableAt ℝ bb t :=
  ((bb_contDiff 1).differentiable (by norm_num)).differentiableAt

theorem cc_diff (t : ℝ) : DifferentiableAt ℝ cc t :=
  ((cc_contDiff 1).differentiable (by norm_num)).differentiableAt

/-- At every `t`, either `b` vanishes near `t` or `c` vanishes near `t`. -/
theorem wronskian (t : ℝ) : cc t * deriv bb t = bb t * deriv cc t := by
  rcases lt_or_ge t (1 / 2) with h | h
  · have hev : bb =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      have hx' : x < 1 / 2 := hx
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    have h0 : bb t = 0 := hev.eq_of_nhds
    rw [hev.deriv_eq, h0]
    simp
  · have h' : (1 / 3 : ℝ) < t := by linarith
    have hev : cc =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h'] with x hx
      have hx' : 1 / 3 < x := hx
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    have h0 : cc t = 0 := hev.eq_of_nhds
    rw [hev.deriv_eq, h0]
    simp

theorem mixed_S (t w : ℝ) : mixed (fun x y => rr x * hh y) t w =
    Real.exp t * w * Real.exp t + (deriv bb t + deriv cc t * w) * cc t +
      (deriv cc t - deriv bb t * w) * (-bb t) := by
  unfold mixed
  simp only [S_coords, Fin.sum_univ_four]
  have d0 : deriv (fun x : ℝ => Real.exp x) t = Real.exp t := (Real.hasDerivAt_exp t).deriv
  have d1 : deriv (fun x : ℝ => Real.exp x * w) t = Real.exp t * w :=
    ((Real.hasDerivAt_exp t).mul_const w).deriv
  have d2 : deriv (fun x : ℝ => bb x + cc x * w) t = deriv bb t + deriv cc t * w :=
    ((bb_diff t).hasDerivAt.add ((cc_diff t).hasDerivAt.mul_const w)).deriv
  have d3 : deriv (fun x : ℝ => cc x - bb x * w) t = deriv cc t - deriv bb t * w :=
    ((cc_diff t).hasDerivAt.sub ((bb_diff t).hasDerivAt.mul_const w)).deriv
  have e0 : deriv (fun _ : ℝ => Real.exp t) w = 0 := deriv_const w _
  have e1 : deriv (fun y : ℝ => Real.exp t * y) w = Real.exp t := by
    simpa only [id, mul_one, one_mul] using ((hasDerivAt_id w).const_mul (Real.exp t)).deriv
  have e2 : deriv (fun y : ℝ => bb t + cc t * y) w = cc t := by
    simpa only [id, mul_one, one_mul] using (((hasDerivAt_id w).const_mul (cc t)).const_add (bb t)).deriv
  have e3 : deriv (fun y : ℝ => cc t - bb t * y) w = -bb t := by
    simpa only [id, mul_one, one_mul] using (((hasDerivAt_id w).const_mul (bb t)).const_sub (cc t)).deriv
  simp [d0, d1, d2, d3, e0, e1, e2, e3]

theorem mixed_T (t w : ℝ) : mixed (fun x y => hh y * rr x) t w =
    w * Real.exp t * Real.exp t + (deriv bb t - w * deriv cc t) * (-cc t) +
      (deriv cc t + w * deriv bb t) * bb t := by
  unfold mixed
  simp only [T_coords, Fin.sum_univ_four]
  have d0 : deriv (fun x : ℝ => Real.exp x) t = Real.exp t := (Real.hasDerivAt_exp t).deriv
  have d1 : deriv (fun x : ℝ => w * Real.exp x) t = w * Real.exp t :=
    ((Real.hasDerivAt_exp t).const_mul w).deriv
  have d2 : deriv (fun x : ℝ => bb x - w * cc x) t = deriv bb t - w * deriv cc t :=
    ((bb_diff t).hasDerivAt.sub ((cc_diff t).hasDerivAt.const_mul w)).deriv
  have d3 : deriv (fun x : ℝ => cc x + w * bb x) t = deriv cc t + w * deriv bb t :=
    ((cc_diff t).hasDerivAt.add ((bb_diff t).hasDerivAt.const_mul w)).deriv
  have e0 : deriv (fun _ : ℝ => Real.exp t) w = 0 := deriv_const w _
  have e1 : deriv (fun y : ℝ => y * Real.exp t) w = Real.exp t := by
    simpa only [id, mul_one, one_mul] using ((hasDerivAt_id w).mul_const (Real.exp t)).deriv
  have e2 : deriv (fun y : ℝ => bb t - y * cc t) w = -cc t := by
    simpa only [id, mul_one, one_mul] using (((hasDerivAt_id w).mul_const (cc t)).const_sub (bb t)).deriv
  have e3 : deriv (fun y : ℝ => cc t + y * bb t) w = bb t := by
    simpa only [id, mul_one, one_mul] using (((hasDerivAt_id w).mul_const (bb t)).const_add (cc t)).deriv
  simp [d0, d1, d2, d3, e0, e1, e2, e3]

theorem OMA.solution : type_of% @OMA.S_mo_239447.main := by
  intro H
  have hr : ∀ (i : Fin 4) (n : ℕ), ContDiff ℝ n (fun t : ℝ => coords (rr t) i) := by
    intro i n
    have hb := bb_contDiff n
    have hc := cc_contDiff n
    fin_cases i
    · exact Real.contDiff_exp
    · exact contDiff_const
    · exact hb
    · exact hc
  have hh' : ∀ (i : Fin 4) (n : ℕ), ContDiff ℝ n (fun w : ℝ => coords (hh w) i) := by
    intro i n
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
  obtain ⟨L, hL⟩ := (H rr hh hr hh').mpr fun t w => by
    rw [mixed_S, mixed_T]
    have := wronskian t
    linear_combination (2 : ℝ) * this
  have hd := L.dist_eq (coords (rr 1 * hh 1)) (coords (rr 0 * hh 0))
  rw [hL, hL, S_coords, S_coords, T_coords, T_coords] at hd
  have b1 : bb 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have c1 : cc 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have b0 : bb 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have c0 : cc 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq] at hd
  simp only [Fin.sum_univ_four, b1, c1, b0, c0] at hd
  rw [Real.sqrt_inj (by positivity) (by positivity)] at hd
  simp [Real.dist_eq] at hd
  norm_num at hd
