import OMAStatements.S_mo_378078
import Mathlib

/-!
Proof for mo-378078 (both readings of 'positive' stated in the statement file).

Route (Schoenberg, by subordination from the Gaussian kernel, with one Gamma integral):
1. Q: sum_ij y_i y_j exp(-t (s_i - s_j)^2) = sum_k (2t)^k / k! * (sum_i y_i exp(-t s_i^2) s_i^k)^2
   is nonnegative, and positive for distinct points and y nonzero (Vandermonde).
2. P: r^(-a) = Gamma(a)^(-1) * integral_0^infinity t^(a-1) exp(-r t) dt turns step 1 into
   positivity of the kernel (eps + (s_i - s_j)^2)^(-a), a > 0, eps > 0.
3. G(eps) = sum_ij y_i y_j (eps + (s_i - s_j)^2)^h has derivative h * P_(1-h)(eps), so it is
   (strictly) increasing on [0, infinity); if sum y = 0 then |G(eps)| <= C eps^(h-1) -> 0.
   Hence G(0) <= 0 (< 0 in the strict case).
4. With the points 0, t_1, .., t_n and the weights -(sum x), x_1, .., x_n the quadratic form of
   the matrix of the post is -G(0). The case h = 1 is 2 (sum x_i t_i)^2.
-/

namespace OMA.P_mo_378078

open Finset MeasureTheory

variable {m : ℕ}

/-- The Gaussian quadratic form. -/
noncomputable def Q (s y : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, y i * y j * Real.exp (-(t * (s i - s j) ^ 2))

lemma Q_hasSum (s y : Fin m → ℝ) (t : ℝ) :
    HasSum (fun k : ℕ => (2 * t) ^ k / (k.factorial : ℝ) *
      (∑ i, y i * Real.exp (-(t * s i ^ 2)) * s i ^ k) ^ 2) (Q s y t) := by
  have h1 : ∀ i j, HasSum (fun k : ℕ => y i * y j *
      (Real.exp (-(t * s i ^ 2)) * Real.exp (-(t * s j ^ 2))) *
        ((2 * t * s i * s j) ^ k / (k.factorial : ℝ)))
      (y i * y j * Real.exp (-(t * (s i - s j) ^ 2))) := by
    intro i j
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * t * s i * s j)).mul_left
      (y i * y j * (Real.exp (-(t * s i ^ 2)) * Real.exp (-(t * s j ^ 2))))
    have e : y i * y j * Real.exp (-(t * (s i - s j) ^ 2)) =
        y i * y j * (Real.exp (-(t * s i ^ 2)) * Real.exp (-(t * s j ^ 2))) *
          NormedSpace.exp (2 * t * s i * s j) := by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, mul_assoc (y i * y j), ← Real.exp_add]
      congr 2
      ring
    rw [e]
    exact h0
  have h2 := hasSum_sum (s := univ) (fun i _ => hasSum_sum (s := univ) (fun j _ => h1 i j))
  have e : (fun k : ℕ => (2 * t) ^ k / (k.factorial : ℝ) *
      (∑ i, y i * Real.exp (-(t * s i ^ 2)) * s i ^ k) ^ 2) = fun k : ℕ => ∑ i, ∑ j, y i * y j *
      (Real.exp (-(t * s i ^ 2)) * Real.exp (-(t * s j ^ 2))) *
        ((2 * t * s i * s j) ^ k / (k.factorial : ℝ)) := by
    funext k
    rw [pow_two (∑ i, y i * Real.exp (-(t * s i ^ 2)) * s i ^ k), Finset.sum_mul_sum,
      Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact h2

lemma Q_nonneg (s y : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Q s y t :=
  (Q_hasSum s y t).nonneg fun k => by positivity

lemma Q_pos {s y : Fin m → ℝ} (hs : Function.Injective s) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < Q s y t := by
  refine lt_of_le_of_ne (Q_nonneg s y ht.le) fun h0 => hy ?_
  have hsum := Q_hasSum s y t
  rw [← h0] at hsum
  have hz := (hasSum_zero_iff_of_nonneg (fun k => by positivity)).1 hsum
  have hv : (fun i => y i * Real.exp (-(t * s i ^ 2))) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hs
    intro k
    have hk := congrFun hz (k : ℕ)
    have hpos : (0 : ℝ) < (2 * t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) := by positivity
    simpa [hpos.ne'] using hk
  funext i
  have hi := congrFun hv i
  simpa [(Real.exp_pos _).ne'] using hi

lemma integrableOn_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have := Real.Gamma_pos_of_pos ha
  positivity

lemma rpow_neg_eq_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r ^ (-a) = (Real.Gamma a)⁻¹ * ∫ t in Set.Ioi 0, t ^ (a - 1) * Real.exp (-(r * t)) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le]
  have := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

/-- The quadratic form of the kernel `(ε + (s i - s j)^2)^(-a)`. -/
noncomputable def P (s y : Fin m → ℝ) (a ε : ℝ) : ℝ :=
  ∑ i, ∑ j, y i * y j * (ε + (s i - s j) ^ 2) ^ (-a)

lemma P_eq (s y : Fin m → ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    P s y a ε = (Real.Gamma a)⁻¹ *
      ∫ t in Set.Ioi 0, ∑ i, ∑ j, y i * y j *
        (t ^ (a - 1) * Real.exp (-((ε + (s i - s j) ^ 2) * t))) := by
  have hr : ∀ i j, 0 < ε + (s i - s j) ^ 2 := fun i j => by positivity
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, rpow_neg_eq_integral ha (hr i j)]
      ring
    · intro j _
      exact (integrableOn_gamma ha (hr i j)).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => (integrableOn_gamma ha (hr i j)).const_mul _

lemma integrand_eq (s y : Fin m → ℝ) (a ε t : ℝ) :
    ∑ i, ∑ j, y i * y j * (t ^ (a - 1) * Real.exp (-((ε + (s i - s j) ^ 2) * t)))
      = t ^ (a - 1) * Real.exp (-(ε * t)) * Q s y t := by
  unfold Q
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have : Real.exp (-((ε + (s i - s j) ^ 2) * t))
      = Real.exp (-(ε * t)) * Real.exp (-(t * (s i - s j) ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

lemma P_nonneg (s y : Fin m → ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : 0 ≤ P s y a ε := by
  rw [P_eq s y ha hε]
  refine mul_nonneg (inv_nonneg.2 (Real.Gamma_pos_of_pos ha).le) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  rw [integrand_eq]
  have ht' : (0 : ℝ) < t := ht
  have := Q_nonneg s y ht'.le
  positivity

lemma P_pos {s y : Fin m → ℝ} (hs : Function.Injective s) (hy : y ≠ 0) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) : 0 < P s y a ε := by
  rw [P_eq s y ha hε]
  refine mul_pos (inv_pos.2 (Real.Gamma_pos_of_pos ha)) ?_
  have hr : ∀ i j, 0 < ε + (s i - s j) ^ 2 := fun i j => by positivity
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < ∑ i, ∑ j, y i * y j *
      (t ^ (a - 1) * Real.exp (-((ε + (s i - s j) ^ 2) * t))) := by
    intro t ht
    rw [integrand_eq]
    have ht' : (0 : ℝ) < t := ht
    have := Q_pos hs hy ht'
    positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => ∑ i, ∑ j, y i * y j *
        (t ^ (a - 1) * Real.exp (-((ε + (s i - s j) ^ 2) * t)))) ∩ Set.Ioi 0 :=
      fun t ht => ⟨(hpos t ht).ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht =>
      (hpos t ht).le)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_gamma ha (hr i j)).const_mul _

/-- The quadratic form of the kernel `(ε + (s i - s j)^2)^h`. -/
noncomputable def G (s y : Fin m → ℝ) (h ε : ℝ) : ℝ :=
  ∑ i, ∑ j, y i * y j * (ε + (s i - s j) ^ 2) ^ h

lemma G_hasDerivAt (s y : Fin m → ℝ) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (G s y h) (h * P s y (1 - h) ε) ε := by
  have hr : ∀ i j, 0 < ε + (s i - s j) ^ 2 := fun i j => by positivity
  have h1 : ∀ i j, HasDerivAt (fun ε : ℝ => y i * y j * (ε + (s i - s j) ^ 2) ^ h)
      (y i * y j * (h * (ε + (s i - s j) ^ 2) ^ (-(1 - h)))) ε := by
    intro i j
    have h0 := (((hasDerivAt_id' ε).add_const ((s i - s j) ^ 2)).rpow_const (p := h)
      (Or.inl (hr i j).ne')).const_mul (y i * y j)
    have e : y i * y j * (h * (ε + (s i - s j) ^ 2) ^ (-(1 - h)))
        = y i * y j * (1 * h * (ε + (s i - s j) ^ 2) ^ (h - 1)) := by
      rw [neg_sub]
      ring
    rw [e]
    exact h0
  have h2 := HasDerivAt.fun_sum (u := univ) fun i _ =>
    HasDerivAt.fun_sum (u := univ) fun j _ => h1 i j
  have e : h * P s y (1 - h) ε
      = ∑ i, ∑ j, y i * y j * (h * (ε + (s i - s j) ^ 2) ^ (-(1 - h))) := by
    unfold P
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact h2

lemma G_continuous (s y : Fin m → ℝ) {h : ℝ} (hh : 0 ≤ h) : Continuous (G s y h) := by
  unfold G
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul ((continuous_id.add continuous_const).rpow_const fun _ => Or.inr hh)

lemma G_mono (s y : Fin m → ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    MonotoneOn (G s y h) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (G_continuous s y h0.le).continuousOn ?_ ?_
  · intro ε hε
    rw [interior_Ici] at hε
    exact (G_hasDerivAt s y h hε).differentiableAt.differentiableWithinAt
  · intro ε hε
    rw [interior_Ici] at hε
    rw [(G_hasDerivAt s y h hε).deriv]
    exact mul_nonneg h0.le (P_nonneg s y (by linarith) hε)

lemma G_strictMono {s y : Fin m → ℝ} (hs : Function.Injective s) (hy : y ≠ 0) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) : StrictMonoOn (G s y h) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (G_continuous s y h0.le).continuousOn ?_
  intro ε hε
  rw [interior_Ici] at hε
  rw [(G_hasDerivAt s y h hε).deriv]
  exact mul_pos h0 (P_pos hs hy (by linarith) hε)

lemma rpow_diff_bound {h ε c : ℝ} (h0 : 0 < h) (h1 : h < 1) (hε : 0 < ε) (hc : 0 ≤ c) :
    |(ε + c) ^ h - ε ^ h| ≤ c * ε ^ (h - 1) := by
  have hlow : ε ^ h ≤ (ε + c) ^ h := Real.rpow_le_rpow hε.le (by linarith) h0.le
  rw [abs_of_nonneg (by linarith)]
  have hb := rpow_one_add_le_one_add_mul_self (s := c / ε)
    (by have : 0 ≤ c / ε := by positivity
        linarith) h0.le h1.le
  have hfac : (ε + c) ^ h = ε ^ h * (1 + c / ε) ^ h := by
    rw [← Real.mul_rpow hε.le (by positivity)]
    congr 1
    field_simp
  have hεh : 0 < ε ^ h := Real.rpow_pos_of_pos hε h
  rw [hfac, Real.rpow_sub_one hε.ne']
  have : ε ^ h * (1 + c / ε) ^ h ≤ ε ^ h * (1 + h * (c / ε)) :=
    mul_le_mul_of_nonneg_left hb hεh.le
  have h3 : ε ^ h * (1 + h * (c / ε)) - ε ^ h = h * (c * (ε ^ h / ε)) := by
    field_simp
    ring
  have h4 : h * (c * (ε ^ h / ε)) ≤ 1 * (c * (ε ^ h / ε)) :=
    mul_le_mul_of_nonneg_right h1.le (by positivity)
  linarith

lemma G_le_bound (s y : Fin m → ℝ) (hy : ∑ i, y i = 0) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    {ε : ℝ} (hε : 0 < ε) :
    G s y h ε ≤ (∑ i, ∑ j, |y i * y j| * (s i - s j) ^ 2) * ε ^ (-(1 - h)) := by
  have hz : ∑ i, ∑ j, y i * y j * ε ^ h = 0 := by
    have : ∑ i, ∑ j, y i * y j * ε ^ h = (∑ i, y i) * (∑ j, y j) * ε ^ h := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    rw [this, hy]; ring
  have hG : G s y h ε = ∑ i, ∑ j, y i * y j * ((ε + (s i - s j) ^ 2) ^ h - ε ^ h) := by
    unfold G
    rw [← sub_zero (∑ i, ∑ j, y i * y j * (ε + (s i - s j) ^ 2) ^ h), ← hz,
      ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hG, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hb := rpow_diff_bound (c := (s i - s j) ^ 2) h0 h1 hε (by positivity)
  rw [show -(1 - h) = h - 1 by ring]
  calc y i * y j * ((ε + (s i - s j) ^ 2) ^ h - ε ^ h)
      ≤ |y i * y j * ((ε + (s i - s j) ^ 2) ^ h - ε ^ h)| := le_abs_self _
    _ = |y i * y j| * |(ε + (s i - s j) ^ 2) ^ h - ε ^ h| := abs_mul _ _
    _ ≤ |y i * y j| * ((s i - s j) ^ 2 * ε ^ (h - 1)) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = |y i * y j| * (s i - s j) ^ 2 * ε ^ (h - 1) := by ring

/-- Conditional negative definiteness of `|s i - s j|^(2h)`, in regularised form. -/
lemma G_nonpos (s y : Fin m → ℝ) (hy : ∑ i, y i = 0) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    {ε : ℝ} (hε : 0 ≤ ε) : G s y h ε ≤ 0 := by
  have hlim : Filter.Tendsto
      (fun δ : ℝ => (∑ i, ∑ j, |y i * y j| * (s i - s j) ^ 2) * δ ^ (-(1 - h)))
      Filter.atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 - h) (by linarith)).const_mul
      (∑ i, ∑ j, |y i * y j| * (s i - s j) ^ 2)
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop ε] with δ hδ
  exact (G_mono s y h0 h1 hε (hε.trans hδ.le) hδ.le).trans
    (G_le_bound s y hy h0 h1 (lt_of_le_of_lt hε hδ))

lemma G_neg {s y : Fin m → ℝ} (hs : Function.Injective s) (hy0 : y ≠ 0) (hy : ∑ i, y i = 0)
    {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : G s y h 0 < 0 :=
  lt_of_lt_of_le (G_strictMono hs hy0 h0 h1 (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 zero_le_one) zero_lt_one) (G_nonpos s y hy h0 h1 zero_le_one)

lemma sq_rpow_eq (d h : ℝ) : (0 + d ^ 2) ^ h = |d| ^ (2 * h) := by
  rw [zero_add, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg d)]
  norm_num

/-- The quadratic form of the matrix of the post equals `-G` at the points `0, t_1, .., t_n`
with the weights `-(x_1 + .. + x_n), x_1, .., x_n`. -/
lemma form_eq {n : ℕ} (t x : Fin n → ℝ) (ht : ∀ i, 0 < t i) {h : ℝ} (h0 : 0 < h) :
    star x ⬝ᵥ (OMA.S_mo_378078.fbmMatrix t h).mulVec x
      = - G (Fin.cons 0 t : Fin (n + 1) → ℝ) (Fin.cons (-∑ i, x i) x) h 0 := by
  have e1 : ∀ j, |0 - t j| ^ (2 * h) = t j ^ (2 * h) := fun j => by
    rw [zero_sub, abs_neg, abs_of_pos (ht j)]
  have e2 : ∀ j, |t j - 0| ^ (2 * h) = t j ^ (2 * h) := fun j => by
    rw [sub_zero, abs_of_pos (ht j)]
  have e3 : |(0 : ℝ) - 0| ^ (2 * h) = 0 := by
    rw [sub_zero, abs_zero, Real.zero_rpow (by positivity)]
  unfold G
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sq_rpow_eq, e1, e2, e3]
  simp only [dotProduct, Matrix.mulVec, OMA.S_mo_378078.fbmMatrix, Matrix.of_apply, star_trivial]
  set A := ∑ i, x i with hA
  have hB : ∀ c : ℝ, ∑ j, c * x j * t j ^ (2 * h) = c * ∑ j, x j * t j ^ (2 * h) := by
    intro c; rw [Finset.mul_sum]; exact sum_congr rfl fun j _ => by ring
  set B := ∑ j, x j * t j ^ (2 * h) with hBdef
  have lhs : ∑ i, x i * ∑ j, (t i ^ (2 * h) + t j ^ (2 * h) - |t i - t j| ^ (2 * h)) * x j
      = B * A + A * B - ∑ i, ∑ j, x i * x j * |t i - t j| ^ (2 * h) := by
    have : ∀ i, x i * ∑ j, (t i ^ (2 * h) + t j ^ (2 * h) - |t i - t j| ^ (2 * h)) * x j
        = x i * t i ^ (2 * h) * A + x i * B - ∑ j, x i * x j * |t i - t j| ^ (2 * h) := by
      intro i
      rw [hA, hBdef, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [lhs, hB]
  have rhs : ∑ i, (x i * -A * t i ^ (2 * h) + ∑ j, x i * x j * |t i - t j| ^ (2 * h))
      = -A * B + ∑ i, ∑ j, x i * x j * |t i - t j| ^ (2 * h) := by
    rw [Finset.sum_add_distrib, hBdef, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [rhs]
  ring

lemma cons_injective {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (hmono : StrictMono t) :
    Function.Injective (Fin.cons 0 t : Fin (n + 1) → ℝ) := by
  refine Fin.cons_injective_iff.2 ⟨?_, hmono.injective⟩
  rintro ⟨i, hi⟩
  exact (ht i).ne' hi

lemma cons_sum {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, (Fin.cons (-∑ i, x i) x : Fin (n + 1) → ℝ) i = 0 := by
  simp [Fin.sum_univ_succ]

lemma isHermitian {n : ℕ} (t : Fin n → ℝ) (h : ℝ) :
    (OMA.S_mo_378078.fbmMatrix t h).IsHermitian := by
  ext i j
  simp only [OMA.S_mo_378078.fbmMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  rw [abs_sub_comm]
  ring

end OMA.P_mo_378078

theorem OMA.solution : type_of% @OMA.S_mo_378078.main := by
  intro n t h ht hmono h0 h1
  have hpd : h < 1 → (OMA.S_mo_378078.fbmMatrix t h).PosDef := by
    intro hlt
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (OMA.P_mo_378078.isHermitian t h) ?_
    intro x hx
    rw [OMA.P_mo_378078.form_eq t x ht h0]
    have hy0 : (Fin.cons (-∑ i, x i) x : Fin (n + 1) → ℝ) ≠ 0 := by
      intro hc
      apply hx
      funext i
      have := congrFun hc i.succ
      simpa using this
    have := OMA.P_mo_378078.G_neg (OMA.P_mo_378078.cons_injective t ht hmono) hy0
      (OMA.P_mo_378078.cons_sum x) h0 hlt
    linarith
  refine ⟨?_, hpd⟩
  rcases lt_or_eq_of_le h1 with hlt | rfl
  · exact (hpd hlt).posSemidef
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (OMA.P_mo_378078.isHermitian t 1) ?_
    intro x
    have key : star x ⬝ᵥ (OMA.S_mo_378078.fbmMatrix t 1).mulVec x
        = 2 * (∑ i, x i * t i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, OMA.S_mo_378078.fbmMatrix, Matrix.of_apply,
        star_trivial, mul_one]
      have e : ∀ i j, t i ^ (2 : ℝ) + t j ^ (2 : ℝ) - |t i - t j| ^ (2 : ℝ) = 2 * (t i * t j) := by
        intro i j
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
          Real.rpow_natCast, sq_abs]
        ring
      simp only [e]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [key]
    positivity
