import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4

/-! Córdoba's planar Kakeya maximal bound for indicators. Directions are discretised at angular
spacing `π/N` with `N = ⌈4/δ⌉`; every tube of width `δ` lies in a tube of width `2δ` around a grid
direction, and each double cap has circle measure at most `16δ`. Cauchy–Schwarz bounds
`∑_j |A ∩ T_j|` by `|A|^{1/2} (∑_{j,k} |T_j ∩ T_k|)^{1/2}`; two tubes at angle `θ` meet in a
parallelogram of area `≤ 4ρ²/|sin θ|`, and Jordan's inequality turns the double sum into a
harmonic sum, `O(log(1/δ)) ≤ C_η δ^{-2η}`. -/

namespace OMA.KakR4

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Pointwise

abbrev E := EuclideanSpace ℝ (Fin 2)

lemma inner2 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma vol_box (c₁ c₂ α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    volume {z : E | |z 0 - c₁| ≤ α ∧ |z 1 - c₂| ≤ β} =
      ENNReal.ofReal (2 * α) * ENNReal.ofReal (2 * β) := by
  have hset : {z : E | |z 0 - c₁| ≤ α ∧ |z 1 - c₂| ≤ β} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        Icc (![c₁ - α, c₂ - β]) (![c₁ + α, c₂ + β]) := by
    ext z
    simp only [mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two]
    simp [abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2 <;> ring

lemma vol_strip (a b : E) (h : a 0 * b 1 - a 1 * b 0 ≠ 0) (c₁ c₂ α β : ℝ) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) :
    volume {y : E | |⟪y, a⟫ - c₁| ≤ α ∧ |⟪y, b⟫ - c₂| ≤ β} =
      ENNReal.ofReal (4 * α * β / |a 0 * b 1 - a 1 * b 0|) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a 0, a 1; b 0, b 1]
  let L : E →ₗ[ℝ] E := Matrix.toEuclideanLin M
  have hdet : LinearMap.det L = a 0 * b 1 - a 1 * b 0 := by
    simp only [L, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
      Matrix.det_fin_two_of, M]
  have hset : {y : E | |⟪y, a⟫ - c₁| ≤ α ∧ |⟪y, b⟫ - c₂| ≤ β} =
      L ⁻¹' {z : E | |z 0 - c₁| ≤ α ∧ |z 1 - c₂| ≤ β} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, L, M, inner2]
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hset, Measure.addHaar_preimage_linearMap volume (hdet ▸ h), vol_box c₁ c₂ α β hα hβ, hdet,
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * α), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv]
  field_simp
  ring


/-- The tube of the statement. -/
def tube (ω x : E) (ρ : ℝ) : Set E := ⋃ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ball (x + t • ω) ρ

noncomputable def perp (ω : E) : E := WithLp.toLp 2 ![-ω 1, ω 0]

lemma perp_apply0 (ω : E) : perp ω 0 = -ω 1 := rfl
lemma perp_apply1 (ω : E) : perp ω 1 = ω 0 := rfl

lemma norm_sq2 (ω : E) : ‖ω‖ ^ 2 = ω 0 ^ 2 + ω 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq_abs]

lemma unit_sq {ω : E} (h : ‖ω‖ = 1) : ω 0 ^ 2 + ω 1 ^ 2 = 1 := by
  rw [← norm_sq2, h]; norm_num

lemma norm_perp (ω : E) : ‖perp ω‖ = ‖ω‖ := by
  have h1 := norm_sq2 (perp ω)
  have h2 := norm_sq2 ω
  rw [perp_apply0, perp_apply1] at h1
  have : ‖perp ω‖ ^ 2 = ‖ω‖ ^ 2 := by rw [h1, h2]; ring
  have h3 := congrArg Real.sqrt this
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

lemma inner_perp (ω : E) : ⟪ω, perp ω⟫ = 0 := by
  rw [inner2, perp_apply0, perp_apply1]; ring

lemma inner_self_unit {ω : E} (h : ‖ω‖ = 1) : ⟪ω, ω⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h]; norm_num

lemma tube_subset_strip {ω : E} (hω : ‖ω‖ = 1) (x : E) (ρ : ℝ) :
    tube ω x ρ ⊆ {y | |⟪y, ω⟫ - ⟪x, ω⟫| ≤ 1 / 2 + ρ ∧ |⟪y, perp ω⟫ - ⟪x, perp ω⟫| ≤ ρ} := by
  intro y hy
  simp only [tube, mem_iUnion, mem_ball] at hy
  obtain ⟨t, ht, hd⟩ := hy
  have hta : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  set w := y - (x + t • ω)
  have hw : ‖w‖ < ρ := by rw [← dist_eq_norm]; exact hd
  have h1 : |⟪w, ω⟫| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w ω; rwa [hω, mul_one] at this
  have h2 : |⟪w, perp ω⟫| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w (perp ω); rwa [norm_perp, hω, mul_one] at this
  have hy' : y = w + (x + t • ω) := by simp [w]
  have e1 : ⟪y, ω⟫ - ⟪x, ω⟫ = ⟪w, ω⟫ + t := by
    rw [hy', inner_add_left, inner_add_left, inner_smul_left, inner_self_unit hω]; simp; ring
  have e2 : ⟪y, perp ω⟫ - ⟪x, perp ω⟫ = ⟪w, perp ω⟫ := by
    rw [hy', inner_add_left, inner_add_left, inner_smul_left, inner_perp]; simp
  refine ⟨?_, ?_⟩
  · rw [e1]
    calc |⟪w, ω⟫ + t| ≤ |⟪w, ω⟫| + |t| := abs_add_le _ _
      _ ≤ 1 / 2 + ρ := by linarith
  · rw [e2]; linarith

lemma decomp {ω : E} (hω : ‖ω‖ = 1) (v : E) : v = ⟪v, ω⟫ • ω + ⟪v, perp ω⟫ • perp ω := by
  have hu := unit_sq hω
  ext i
  fin_cases i
  · simp [inner2, perp_apply0, perp_apply1]
    linear_combination (-(v 0)) * hu
  · simp [inner2, perp_apply0, perp_apply1]
    linear_combination (-(v 1)) * hu

lemma strip_subset_tube {ω : E} (hω : ‖ω‖ = 1) (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    {y | |⟪y, ω⟫ - ⟪x, ω⟫| ≤ 1 / 2 ∧ |⟪y, perp ω⟫ - ⟪x, perp ω⟫| ≤ ρ / 2} ⊆ tube ω x ρ := by
  rintro y ⟨h1, h2⟩
  simp only [tube, mem_iUnion, mem_ball]
  refine ⟨⟪y - x, ω⟫, ?_, ?_⟩
  · rw [inner_sub_left]; exact ⟨by linarith [(abs_le.mp h1).1], (abs_le.mp h1).2⟩
  · have hdec := decomp hω (y - x)
    have : y - (x + ⟪y - x, ω⟫ • ω) = ⟪y - x, perp ω⟫ • perp ω := by
      rw [sub_add_eq_sub_sub]
      conv_lhs => arg 1; rw [hdec]
      abel
    rw [dist_eq_norm, this, norm_smul, norm_perp, hω, mul_one, Real.norm_eq_abs, inner_sub_left]
    linarith

lemma vol_tube_ge {ω : E} (hω : ‖ω‖ = 1) (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal ρ ≤ volume (tube ω x ρ) := by
  have hdet : ω 0 * perp ω 1 - ω 1 * perp ω 0 = 1 := by
    rw [perp_apply0, perp_apply1]; linarith [unit_sq hω]
  have := vol_strip ω (perp ω) (by rw [hdet]; norm_num) ⟪x, ω⟫ ⟪x, perp ω⟫ (1 / 2) (ρ / 2)
    (by norm_num) (by linarith)
  rw [hdet] at this
  calc ENNReal.ofReal ρ = volume {y | |⟪y, ω⟫ - ⟪x, ω⟫| ≤ 1 / 2 ∧
        |⟪y, perp ω⟫ - ⟪x, perp ω⟫| ≤ ρ / 2} := by rw [this]; congr 1; norm_num; ring
    _ ≤ _ := measure_mono (strip_subset_tube hω x hρ)

lemma vol_tube_le {ω : E} (hω : ‖ω‖ = 1) (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (tube ω x ρ) ≤ ENNReal.ofReal (4 * (1 / 2 + ρ) * ρ) := by
  have hdet : ω 0 * perp ω 1 - ω 1 * perp ω 0 = 1 := by
    rw [perp_apply0, perp_apply1]; linarith [unit_sq hω]
  have := vol_strip ω (perp ω) (by rw [hdet]; norm_num) ⟪x, ω⟫ ⟪x, perp ω⟫ (1 / 2 + ρ) ρ
    (by positivity) hρ
  rw [hdet, abs_one, div_one] at this
  rw [← this]
  exact measure_mono (tube_subset_strip hω x ρ)

lemma tube_neg (ω x : E) (ρ : ℝ) : tube (-ω) x ρ = tube ω x ρ := by
  ext y
  simp only [tube, mem_iUnion, mem_ball, exists_prop]
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using h⟩
  · rintro ⟨t, ht, h⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using h⟩

lemma tube_mono_dir {ω v : E} {r : ℝ} (h : ‖ω - v‖ ≤ r) (x : E) (ρ : ℝ) :
    tube ω x ρ ⊆ tube v x (ρ + r / 2) := by
  intro y hy
  simp only [tube, mem_iUnion, mem_ball, exists_prop] at hy ⊢
  obtain ⟨t, ht, hd⟩ := hy
  refine ⟨t, ht, ?_⟩
  have hta : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have : dist (x + t • ω) (x + t • v) ≤ r / 2 := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖ω - v‖ ≤ (1 / 2) * r := mul_le_mul hta h (norm_nonneg _) (by norm_num)
      _ = r / 2 := by ring
  calc dist y (x + t • v) ≤ dist y (x + t • ω) + dist (x + t • ω) (x + t • v) :=
        dist_triangle _ _ _
    _ < ρ + r / 2 := by linarith

lemma tube_mono_rad (ω x : E) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : tube ω x ρ ⊆ tube ω x ρ' := by
  intro y hy
  simp only [tube, mem_iUnion, mem_ball, exists_prop] at hy ⊢
  obtain ⟨t, ht, hd⟩ := hy
  exact ⟨t, ht, lt_of_lt_of_le hd h⟩

lemma measurableSet_tube (ω x : E) (ρ : ℝ) : MeasurableSet (tube ω x ρ) :=
  (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet

/-- Direction at angle `θ`. -/
noncomputable def dir (θ : ℝ) : E := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

lemma dir_apply0 (θ : ℝ) : dir θ 0 = Real.cos θ := rfl
lemma dir_apply1 (θ : ℝ) : dir θ 1 = Real.sin θ := rfl

lemma norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  have h := norm_sq2 (dir θ)
  rw [dir_apply0, dir_apply1, Real.cos_sq_add_sin_sq] at h
  have h0 : 0 ≤ ‖dir θ‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖dir θ‖ - 1), sq_nonneg (‖dir θ‖ + 1)]

lemma vol_inter_le (θ φ : ℝ) (hs : Real.sin (φ - θ) ≠ 0) (x x' : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (tube (dir θ) x ρ ∩ tube (dir φ) x' ρ) ≤
      ENNReal.ofReal (4 * ρ * ρ / |Real.sin (φ - θ)|) := by
  have hdet : perp (dir θ) 0 * perp (dir φ) 1 - perp (dir θ) 1 * perp (dir φ) 0 =
      Real.sin (φ - θ) := by
    rw [perp_apply0, perp_apply1, perp_apply0, perp_apply1, dir_apply0, dir_apply1, dir_apply0,
      dir_apply1, Real.sin_sub]; ring
  have := vol_strip (perp (dir θ)) (perp (dir φ)) (by rw [hdet]; exact hs)
    ⟪x, perp (dir θ)⟫ ⟪x', perp (dir φ)⟫ ρ ρ hρ hρ
  rw [hdet] at this
  rw [← this]
  apply measure_mono
  rintro y ⟨h1, h2⟩
  exact ⟨(tube_subset_strip (norm_dir θ) x ρ h1).2, (tube_subset_strip (norm_dir φ) x' ρ h2).2⟩


/-- The surface measure on the unit circle. -/
noncomputable abbrev sig : Measure E := (volume : Measure E).toSphere.map Subtype.val

/-- A closed cap of the unit circle. -/
def cap (v : E) (r : ℝ) : Set E := {ω | ‖ω‖ = 1 ∧ ‖ω - v‖ ≤ r}

lemma measurableSet_cap (v : E) (r : ℝ) : MeasurableSet (cap v r) := by
  have hc : Continuous (fun ω : E ↦ ‖ω - v‖) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet

lemma sig_eq (S : Set E) (hS : MeasurableSet S) (hsub : S ⊆ sphere 0 1) :
    sig S = 2 * volume (Ioo (0 : ℝ) 1 • S) := by
  have himage : (Subtype.val : sphere (0 : E) 1 → E) '' (Subtype.val ⁻¹' S) = S := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩; exact hy
    · intro x hx; exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  rw [Measure.map_apply measurable_subtype_coe hS,
    Measure.toSphere_apply' _ (hS.preimage measurable_subtype_coe), himage]
  simp

lemma sig_cap_le {v : E} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    sig (cap v r) ≤ ENNReal.ofReal (8 * r) := by
  have hsub : cap v r ⊆ sphere 0 1 := fun ω hω => by simpa using hω.1
  rw [sig_eq _ (measurableSet_cap v r) hsub]
  have hdet : v 0 * perp v 1 - v 1 * perp v 0 = 1 := by
    rw [perp_apply0, perp_apply1]; linarith [unit_sq hv]
  have hbox := vol_strip v (perp v) (by rw [hdet]; norm_num) 0 0 1 r (by norm_num) hr
  rw [hdet, abs_one, div_one] at hbox
  have hcont : Ioo (0 : ℝ) 1 • cap v r ⊆ {y | |⟪y, v⟫ - 0| ≤ 1 ∧ |⟪y, perp v⟫ - 0| ≤ r} := by
    intro y hy
    obtain ⟨t, ht, ω, hω, rfl⟩ := Set.mem_smul.mp hy
    have h1 : |⟪t • ω, v⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (t • ω) v
      rw [norm_smul, hω.1, hv, Real.norm_eq_abs, abs_of_pos ht.1] at this
      linarith [ht.2]
    have h2 : |⟪t • ω, perp v⟫| ≤ r := by
      have e : ⟪t • ω, perp v⟫ = t * ⟪ω - v, perp v⟫ := by
        rw [inner_smul_left, inner_sub_left, inner_perp]; simp
      have := abs_real_inner_le_norm (ω - v) (perp v)
      rw [norm_perp, hv, mul_one] at this
      rw [e, abs_mul, abs_of_pos ht.1]
      calc t * |⟪ω - v, perp v⟫| ≤ 1 * r :=
            mul_le_mul ht.2.le (this.trans hω.2) (abs_nonneg _) zero_le_one
        _ = r := one_mul r
    exact ⟨by simpa using h1, by simpa using h2⟩
  calc 2 * volume (Ioo (0 : ℝ) 1 • cap v r) ≤ 2 * ENNReal.ofReal (4 * 1 * r) := by
        rw [← hbox]; gcongr
    _ = ENNReal.ofReal (8 * r) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

lemma one_le_sig_univ : 1 ≤ sig univ := by
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    Measure.toSphere_apply_univ', measure_diff_null (measure_singleton _), EuclideanSpace.volume_ball_fin_two]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal Real.pi := this
    _ ≤ 2 * ENNReal.ofReal Real.pi := by
        calc ENNReal.ofReal Real.pi = 1 * ENNReal.ofReal Real.pi := (one_mul _).symm
          _ ≤ 2 * ENNReal.ofReal Real.pi := by gcongr; norm_num

lemma norm_dir_sub (a b : ℝ) : ‖dir a - dir b‖ ≤ |a - b| := by
  have h := norm_sq2 (dir a - dir b)
  simp only [PiLp.sub_apply, dir_apply0, dir_apply1] at h
  have hc := Real.one_sub_sq_div_two_le_cos (x := a - b)
  have : ‖dir a - dir b‖ ^ 2 ≤ |a - b| ^ 2 := by
    rw [h, sq_abs, Real.cos_sub] at *
    nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]
  nlinarith [norm_nonneg (dir a - dir b), abs_nonneg (a - b)]

lemma exists_angle {ω : E} (hω : ‖ω‖ = 1) : ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ Real.pi ∧
    (ω = dir φ ∨ ω = -dir φ) := by
  set z : ℂ := ⟨ω 0, ω 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have := unit_sq hω
    simp only [z]
    rw [show ω 0 * ω 0 + ω 1 * ω 1 = 1 by nlinarith, Real.sqrt_one]
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hc : Real.cos (Complex.arg z) = ω 0 := by rw [Complex.cos_arg hz0, hz, div_one]
  have hs : Real.sin (Complex.arg z) = ω 1 := by rw [Complex.sin_arg, hz, div_one]
  have hdir : ω = dir (Complex.arg z) := by
    ext i; fin_cases i
    · exact hc.symm
    · exact hs.symm
  rcases le_or_gt 0 (Complex.arg z) with h0 | h0
  · exact ⟨Complex.arg z, h0, Complex.arg_le_pi z, Or.inl hdir⟩
  · refine ⟨Complex.arg z + Real.pi, by linarith [Complex.neg_pi_lt_arg z], by linarith,
      Or.inr ?_⟩
    rw [hdir]
    ext i; fin_cases i
    · simp [dir_apply0, Real.cos_add_pi]
    · simp [dir_apply1, Real.sin_add_pi]

lemma exists_near (N : ℕ) (hN : 0 < N) {ω : E} (hω : ‖ω‖ = 1) :
    ∃ j < N, ‖ω - dir (Real.pi * j / N)‖ ≤ Real.pi / N ∨
      ‖ω - -dir (Real.pi * j / N)‖ ≤ Real.pi / N := by
  obtain ⟨φ, h0, hπ, hcase⟩ := exists_angle hω
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set j := min ⌊φ * N / Real.pi⌋₊ (N - 1)
  have hj : j < N := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hclose : |φ - Real.pi * j / N| ≤ Real.pi / N := by
    have hpi := Real.pi_pos
    have hfl := Nat.floor_le (show 0 ≤ φ * N / Real.pi by positivity)
    have hlt := Nat.lt_floor_add_one (φ * N / Real.pi)
    have hle : φ * N / Real.pi ≤ N := by
      rw [div_le_iff₀ hpi]; nlinarith
    have key : |φ * N - Real.pi * j| ≤ Real.pi := by
      rw [abs_le]
      rcases le_total ⌊φ * N / Real.pi⌋₊ (N - 1) with hm | hm
      · have hjeq : (j : ℝ) = ⌊φ * N / Real.pi⌋₊ := by simp [j, min_eq_left hm]
        rw [hjeq]
        have h1 : φ * N / Real.pi < ⌊φ * N / Real.pi⌋₊ + 1 := hlt
        rw [div_lt_iff₀ hpi] at h1
        have h2 : (⌊φ * N / Real.pi⌋₊ : ℝ) ≤ φ * N / Real.pi := hfl
        rw [le_div_iff₀ hpi] at h2
        constructor <;> nlinarith
      · have hjeq : (j : ℝ) = (N : ℝ) - 1 := by
          simp only [j, min_eq_right hm]; push_cast [Nat.cast_sub (show 1 ≤ N by omega)]; ring
        have h2 : ((N - 1 : ℕ) : ℝ) ≤ φ * N / Real.pi :=
          le_trans (by exact_mod_cast hm) hfl
        push_cast [Nat.cast_sub (show 1 ≤ N by omega)] at h2
        rw [le_div_iff₀ hpi] at h2
        rw [hjeq]
        constructor <;> nlinarith
    have e : φ - Real.pi * j / N = (φ * N - Real.pi * j) / N := by field_simp
    rw [e, abs_div, abs_of_pos hNr]
    exact div_le_div_of_nonneg_right key hNr.le
  refine ⟨j, hj, ?_⟩
  rcases hcase with h | h
  · left; rw [h]; exact (norm_dir_sub _ _).trans hclose
  · right; rw [h, sub_neg_eq_add, neg_add_eq_sub]
    rw [← norm_neg, neg_sub]
    exact (norm_dir_sub _ _).trans hclose


lemma ind_sq (S : Set E) (y : E) : S.indicator (1 : E → ℝ≥0∞) y ^ (2 : ℝ) = S.indicator 1 y := by
  by_cases h : y ∈ S <;> simp [h]

lemma holder_sum (A : Set E) (hA : MeasurableSet A) (N : ℕ) (T : ℕ → Set E)
    (hT : ∀ j, MeasurableSet (T j)) :
    ∑ j ∈ Finset.range N, volume (A ∩ T j) ≤ volume A ^ (1 / 2 : ℝ) *
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, volume (T j ∩ T k)) ^ (1 / 2 : ℝ) := by
  set f : E → ℝ≥0∞ := A.indicator 1
  set g : E → ℝ≥0∞ := fun y => ∑ j ∈ Finset.range N, (T j).indicator 1 y
  have hf : Measurable f := measurable_one.indicator hA
  have hg : Measurable g := Finset.measurable_sum _ fun j _ => measurable_one.indicator (hT j)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have hL : ∫⁻ y, (f * g) y = ∑ j ∈ Finset.range N, volume (A ∩ T j) := by
    have : ∀ y, (f * g) y = ∑ j ∈ Finset.range N, (A ∩ T j).indicator 1 y := by
      intro y
      simp only [Pi.mul_apply, g, Finset.mul_sum, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : y ∈ A <;> by_cases h2 : y ∈ T j <;> simp [h1, h2]
    simp_rw [this]
    rw [lintegral_finset_sum _ fun j _ => measurable_one.indicator (hA.inter (hT j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact lintegral_indicator_one (hA.inter (hT j))
  have hF : ∫⁻ y, f y ^ (2 : ℝ) = volume A := by
    simp_rw [f, ind_sq]; exact lintegral_indicator_one hA
  have hG : ∫⁻ y, g y ^ (2 : ℝ) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, volume (T j ∩ T k) := by
    have : ∀ y, g y ^ (2 : ℝ) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (T j ∩ T k).indicator 1 y := by
      intro y
      rw [ENNReal.rpow_two, sq]
      simp only [g, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : y ∈ T j <;> by_cases h2 : y ∈ T k <;> simp [h1, h2]
    simp_rw [this]
    rw [lintegral_finset_sum _ fun j _ =>
      Finset.measurable_sum _ fun k _ => measurable_one.indicator ((hT j).inter (hT k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_finset_sum _ fun k _ => measurable_one.indicator ((hT j).inter (hT k))]
    exact Finset.sum_congr rfl fun k _ => lintegral_indicator_one ((hT j).inter (hT k))
  rw [hL, hF, hG] at hH
  simpa using hH


/-- Harmonic sum `∑_{v=1}^N 1/v` in `ℝ`. -/
noncomputable def H (N : ℕ) : ℝ := ∑ v ∈ Finset.Icc 1 N, (1 : ℝ) / v

lemma H_le (N : ℕ) : H N ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  have : H N = ((∑ i ∈ Finset.Icc 1 N, ((i : ℚ))⁻¹ : ℚ) : ℝ) := by
    simp [H, one_div]
  rw [this]; exact_mod_cast h

lemma sum_inv_inj (N : ℕ) (s : Finset ℕ) (φ : ℕ → ℕ) (hinj : Set.InjOn φ s)
    (hr : ∀ k ∈ s, 1 ≤ φ k ∧ φ k ≤ N) : ∑ k ∈ s, (1 : ℝ) / φ k ≤ H N := by
  rw [← Finset.sum_image (f := fun v : ℕ => (1 : ℝ) / v) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mpr (hr k hk)
  · intro v _ _; positivity

/-- Circular gap. -/
def D (j k : ℕ) : ℕ := if j < k then k - j else j - k

lemma split_sum (N j : ℕ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) :
    ∑ k ∈ (Finset.range N).filter (· ≠ j), F k ≤
      ∑ k ∈ (Finset.range N).filter (· < j), F k + ∑ k ∈ (Finset.range N).filter (j < ·), F k := by
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
      rcases lt_or_gt_of_ne hk.2 with h | h
      · exact Or.inl ⟨hk.1, h⟩
      · exact Or.inr ⟨hk.1, h⟩
    · intro k _ _; exact hF k
  · rw [Finset.disjoint_filter]; intro k _ h1 h2; omega

lemma sum_D (N j : ℕ) (hj : j < N) :
    ∑ k ∈ (Finset.range N).filter (· ≠ j), ((1 : ℝ) / D j k + 1 / (N - D j k : ℕ)) ≤ 4 * H N := by
  have hnn : ∀ k, (0 : ℝ) ≤ 1 / D j k + 1 / (N - D j k : ℕ) := fun k => by positivity
  refine (split_sum N j _ hnn).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ (Finset.range N).filter (· < j), (1 : ℝ) / D j k ≤ H N := by
    apply sum_inv_inj N _ (D j)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      simp only [D] at hab; split_ifs at hab <;> omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [D]; split_ifs <;> omega
  have h2 : ∑ k ∈ (Finset.range N).filter (· < j), (1 : ℝ) / (N - D j k : ℕ) ≤ H N := by
    apply sum_inv_inj N _ (fun k => N - D j k)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      simp only [D] at hab; split_ifs at hab <;> omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [D]; split_ifs <;> omega
  have h3 : ∑ k ∈ (Finset.range N).filter (j < ·), (1 : ℝ) / D j k ≤ H N := by
    apply sum_inv_inj N _ (D j)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      simp only [D] at hab; split_ifs at hab <;> omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [D]; split_ifs <;> omega
  have h4 : ∑ k ∈ (Finset.range N).filter (j < ·), (1 : ℝ) / (N - D j k : ℕ) ≤ H N := by
    apply sum_inv_inj N _ (fun k => N - D j k)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      simp only [D] at hab; split_ifs at hab <;> omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [D]; split_ifs <;> omega
  linarith


lemma sin_nonneg_frac (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) :
    0 ≤ Real.sin (Real.pi * m / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [div_le_iff₀ hNr]
  have : (m : ℝ) ≤ N := by exact_mod_cast hm
  nlinarith [Real.pi_pos]

lemma abs_sin_eq (N j k : ℕ) (hj : j < N) (hk : k < N) (hne : j ≠ k) :
    |Real.sin (Real.pi * k / N - Real.pi * j / N)| = Real.sin (Real.pi * (D j k : ℕ) / N) := by
  have hN : 0 < N := by omega
  rcases lt_or_gt_of_ne hne with h | h
  · have hD : ((D j k : ℕ) : ℝ) = (k : ℝ) - j := by
      simp only [D, if_pos h]; rw [Nat.cast_sub h.le]
    have e : Real.pi * k / N - Real.pi * j / N = Real.pi * (D j k : ℕ) / N := by rw [hD]; ring
    rw [e]
    exact abs_of_nonneg (sin_nonneg_frac N _ hN (by simp only [D, if_pos h]; omega))
  · have hD : ((D j k : ℕ) : ℝ) = (j : ℝ) - k := by
      simp only [D, if_neg (by omega : ¬ j < k)]; rw [Nat.cast_sub h.le]
    have e : Real.pi * k / N - Real.pi * j / N = -(Real.pi * (D j k : ℕ) / N) := by rw [hD]; ring
    rw [e, Real.sin_neg, abs_neg]
    exact abs_of_nonneg (sin_nonneg_frac N _ hN (by simp only [D, if_neg (by omega : ¬ j < k)]; omega))

lemma sin_ge (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    2 / N * min (m : ℝ) ((N - m : ℕ) : ℝ) ≤ Real.sin (Real.pi * m / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpi := Real.pi_pos
  have hNm : ((N - m : ℕ) : ℝ) = N - m := by rw [Nat.cast_sub hmN.le]
  rcases le_total (2 * m) N with h2 | h2
  · have hx : Real.pi * m / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hNr]
      have : (2 * m : ℝ) ≤ N := by exact_mod_cast h2
      nlinarith
    have := Real.mul_le_sin (by positivity) hx
    calc 2 / N * min (m : ℝ) ((N - m : ℕ) : ℝ) ≤ 2 / N * m :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 2 / Real.pi * (Real.pi * m / N) := by field_simp
      _ ≤ _ := this
  · have hs : Real.sin (Real.pi * m / N) = Real.sin (Real.pi * ((N - m : ℕ) : ℝ) / N) := by
      rw [hNm, ← Real.sin_pi_sub]; congr 1; field_simp
    have hx : Real.pi * ((N - m : ℕ) : ℝ) / N ≤ Real.pi / 2 := by
      rw [hNm, div_le_iff₀ hNr]
      have : (N : ℝ) ≤ 2 * m := by exact_mod_cast h2
      nlinarith
    have hnn : (0 : ℝ) ≤ Real.pi * ((N - m : ℕ) : ℝ) / N := by positivity
    have := Real.mul_le_sin hnn hx
    rw [hs]
    calc 2 / N * min (m : ℝ) ((N - m : ℕ) : ℝ) ≤ 2 / N * ((N - m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 2 / Real.pi * (Real.pi * ((N - m : ℕ) : ℝ) / N) := by field_simp
      _ ≤ _ := this

lemma inv_abs_sin_le (N j k : ℕ) (hj : j < N) (hk : k < N) (hne : j ≠ k) :
    1 / |Real.sin (Real.pi * k / N - Real.pi * j / N)| ≤
      N / 2 * ((1 : ℝ) / D j k + 1 / (N - D j k : ℕ)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hD1 : 1 ≤ D j k := by simp only [D]; split_ifs <;> omega
  have hDN : D j k < N := by simp only [D]; split_ifs <;> omega
  rw [abs_sin_eq N j k hj hk hne]
  have hs := sin_ge N (D j k) hD1 hDN
  have hm : (1 : ℝ) ≤ D j k := by exact_mod_cast hD1
  have hm' : (1 : ℝ) ≤ ((N - D j k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - D j k by omega)
  have hmin : 1 ≤ min (D j k : ℝ) ((N - D j k : ℕ) : ℝ) := le_min hm hm'
  have hpos : 0 < 2 / N * min (D j k : ℝ) ((N - D j k : ℕ) : ℝ) := by positivity
  calc 1 / Real.sin (Real.pi * (D j k : ℕ) / N)
      ≤ 1 / (2 / N * min (D j k : ℝ) ((N - D j k : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le hpos hs
    _ = N / 2 * (1 / min (D j k : ℝ) ((N - D j k : ℕ) : ℝ)) := by field_simp
    _ ≤ N / 2 * ((1 : ℝ) / D j k + 1 / (N - D j k : ℕ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total (D j k : ℝ) ((N - D j k : ℕ) : ℝ) with h | h
        · rw [min_eq_left h]; have : (0 : ℝ) ≤ 1 / ((N - D j k : ℕ) : ℝ) := by positivity
          linarith
        · rw [min_eq_right h]; have : (0 : ℝ) ≤ 1 / (D j k : ℝ) := by positivity
          linarith

/-- Pair weights. -/
noncomputable def w (N : ℕ) (ρ : ℝ) (j k : ℕ) : ℝ :=
  if j = k then 4 * (1 / 2 + ρ) * ρ else 4 * ρ * ρ / |Real.sin (Real.pi * k / N - Real.pi * j / N)|

lemma sum_w_le (N : ℕ) (hN : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, w N ρ j k ≤
      N * (4 * (1 / 2 + ρ) * ρ) + 8 * ρ ^ 2 * N ^ 2 * H N := by
  have hrow : ∀ j ∈ Finset.range N, ∑ k ∈ Finset.range N, w N ρ j k ≤
      4 * (1 / 2 + ρ) * ρ + 8 * ρ ^ 2 * N * H N := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)]
    have hjj : w N ρ j j = 4 * (1 / 2 + ρ) * ρ := by simp [w]
    rw [hjj]
    have herase : (Finset.range N).erase j = (Finset.range N).filter (· ≠ j) := by
      ext k; simp [and_comm]
    rw [herase]
    have hb : ∀ k ∈ (Finset.range N).filter (· ≠ j), w N ρ j k ≤
        2 * ρ ^ 2 * N * ((1 : ℝ) / D j k + 1 / (N - D j k : ℕ)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hne : j ≠ k := fun h => hk.2 h.symm
      simp only [w, if_neg hne]
      have := inv_abs_sin_le N j k hj hk.1 hne
      calc 4 * ρ * ρ / |Real.sin (Real.pi * k / N - Real.pi * j / N)|
          = 4 * ρ * ρ * (1 / |Real.sin (Real.pi * k / N - Real.pi * j / N)|) := by ring
        _ ≤ 4 * ρ * ρ * (N / 2 * ((1 : ℝ) / D j k + 1 / (N - D j k : ℕ))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have := (Finset.sum_le_sum hb).trans_eq (Finset.mul_sum _ _ _).symm
    have h4 := sum_D N j hj
    have : ∑ k ∈ (Finset.range N).filter (· ≠ j), w N ρ j k ≤ 2 * ρ ^ 2 * N * (4 * H N) :=
      this.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    linarith
  calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, w N ρ j k
      ≤ ∑ j ∈ Finset.range N, (4 * (1 / 2 + ρ) * ρ + 8 * ρ ^ 2 * N * H N) := Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring


lemma setLIntegral_ind (A T : Set E) (hA : MeasurableSet A) :
    (∫⁻ y in T, ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) = volume (A ∩ T) := by
  have : (fun y => ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) = A.indicator 1 := by
    funext y; by_cases h : y ∈ A <;> simp [h]
  rw [this, lintegral_indicator_one hA, Measure.restrict_apply hA]

/-- The double cap around direction `j`. -/
def capPM (N : ℕ) (δ : ℝ) (j : ℕ) : Set E :=
  cap (dir (Real.pi * j / N)) δ ∪ cap (-dir (Real.pi * j / N)) δ

lemma pointwise (A : Set E) (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (hN : 0 < N)
    (hNδ : Real.pi / N ≤ δ) (ω : E) (hω : ‖ω‖ = 1) :
    (⨆ x, (∫⁻ y in tube ω x δ, ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / volume (tube ω x δ)) ≤
      ∑ j ∈ Finset.range N, (capPM N δ j).indicator
        (fun _ => (⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ))) / ENNReal.ofReal δ)
        ω := by
  obtain ⟨j, hj, hcase⟩ := exists_near N hN hω
  have hsub : ∀ x, tube ω x δ ⊆ tube (dir (Real.pi * j / N)) x (2 * δ) := by
    intro x
    rcases hcase with h | h
    · exact (tube_mono_dir (h.trans hNδ) x δ).trans (tube_mono_rad _ _ (by linarith))
    · have := tube_mono_dir (h.trans hNδ) x δ
      rw [tube_neg] at this
      exact this.trans (tube_mono_rad _ _ (by linarith))
  have hmem : ω ∈ capPM N δ j := by
    rcases hcase with h | h
    · exact Or.inl ⟨hω, h.trans hNδ⟩
    · exact Or.inr ⟨hω, h.trans hNδ⟩
  calc (⨆ x, (∫⁻ y in tube ω x δ, ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / volume (tube ω x δ))
      ≤ (⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ))) / ENNReal.ofReal δ := by
        refine iSup_le fun x => ?_
        rw [setLIntegral_ind A _ hA]
        exact ENNReal.div_le_div ((measure_mono (inter_subset_inter_right _ (hsub x))).trans
          (le_iSup (fun x => volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ))) x))
          (vol_tube_ge hω x hδ)
    _ = (capPM N δ j).indicator
        (fun _ => (⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ))) / ENNReal.ofReal δ)
        ω := (indicator_of_mem hmem (fun _ =>
          (⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ))) / ENNReal.ofReal δ)).symm
    _ ≤ _ := Finset.single_le_sum (f := fun j => (capPM N δ j).indicator
        (fun _ => (⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ))) / ENNReal.ofReal δ)
        ω) (fun i _ => bot_le) (Finset.mem_range.mpr hj)

lemma measurableSet_capPM (N : ℕ) (δ : ℝ) (j : ℕ) : MeasurableSet (capPM N δ j) :=
  (measurableSet_cap _ _).union (measurableSet_cap _ _)

lemma sig_capPM_le (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    sig (capPM N δ j) ≤ 16 * ENNReal.ofReal δ := by
  calc sig (capPM N δ j) ≤ sig (cap (dir (Real.pi * j / N)) δ) +
        sig (cap (-dir (Real.pi * j / N)) δ) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (8 * δ) + ENNReal.ofReal (8 * δ) := by
        gcongr
        · exact sig_cap_le (norm_dir _) hδ
        · exact sig_cap_le (by rw [norm_neg]; exact norm_dir _) hδ
    _ = 16 * ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring


lemma integral_le (A : Set E) (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (hN : 0 < N)
    (hNδ : Real.pi / N ≤ δ) :
    ∫⁻ ω, (⨆ x, (∫⁻ y in tube ω x δ, ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) /
      volume (tube ω x δ)) ∂sig ≤
      16 * ∑ j ∈ Finset.range N, ⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ)) := by
  set M : ℕ → ℝ≥0∞ := fun j =>
    (⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ))) / ENNReal.ofReal δ
  set Gs : E → ℝ≥0∞ := fun ω => ∑ j ∈ Finset.range N, (capPM N δ j).indicator (fun _ => M j) ω
  have hGs : Measurable Gs :=
    Finset.measurable_sum _ fun j _ => measurable_const.indicator (measurableSet_capPM N δ j)
  calc ∫⁻ ω, (⨆ x, (∫⁻ y in tube ω x δ, ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) /
        volume (tube ω x δ)) ∂sig
      ≤ ∫⁻ p, (⨆ x, (∫⁻ y in tube p.1 x δ, ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) /
        volume (tube p.1 x δ)) ∂((volume : Measure E).toSphere) := lintegral_map_le _ _
    _ ≤ ∫⁻ p, Gs p.1 ∂((volume : Measure E).toSphere) := by
        refine lintegral_mono fun p => ?_
        have hp : ‖(p : E)‖ = 1 := by simpa using p.2
        exact pointwise A hA hδ N hN hNδ p.1 hp
    _ = ∫⁻ ω, Gs ω ∂sig := (lintegral_map hGs measurable_subtype_coe).symm
    _ = ∑ j ∈ Finset.range N, M j * sig (capPM N δ j) := by
        rw [lintegral_finset_sum _ fun j _ => measurable_const.indicator (measurableSet_capPM N δ j)]
        exact Finset.sum_congr rfl fun j _ => lintegral_indicator_const (measurableSet_capPM N δ j) _
    _ ≤ ∑ j ∈ Finset.range N, M j * (16 * ENNReal.ofReal δ) := by
        gcongr with j _; exact sig_capPM_le N hδ.le j
    _ = 16 * ∑ j ∈ Finset.range N, ⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x (2 * δ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h0 : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
        have ht : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
        simp only [M]
        rw [mul_left_comm, ENNReal.div_mul_cancel h0 ht]

lemma pair_le (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (j k : ℕ) (hj : j < N) (hk : k < N) (x x' : E) :
    volume (tube (dir (Real.pi * j / N)) x ρ ∩ tube (dir (Real.pi * k / N)) x' ρ) ≤
      ENNReal.ofReal (w N ρ j k) := by
  by_cases hjk : j = k
  · subst hjk
    simp only [w, if_pos rfl]
    exact (measure_mono inter_subset_left).trans (vol_tube_le (norm_dir _) x hρ)
  · simp only [w, if_neg hjk]
    have hD1 : 1 ≤ D j k := by simp only [D]; split_ifs <;> omega
    have hDN : D j k < N := by simp only [D]; split_ifs <;> omega
    have hs : Real.sin (Real.pi * k / N - Real.pi * j / N) ≠ 0 := by
      intro h0
      have := abs_sin_eq N j k hj hk hjk
      rw [h0, abs_zero] at this
      have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hpos : 0 < Real.sin (Real.pi * (D j k : ℕ) / N) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (1 : ℝ) ≤ D j k := by exact_mod_cast hD1
          positivity
        · rw [div_lt_iff₀ hNr]
          have : ((D j k : ℕ) : ℝ) < N := by exact_mod_cast hDN
          nlinarith [Real.pi_pos]
      linarith
    exact vol_inter_le _ _ hs x x' hρ

lemma sum_sup_le (A : Set E) (hA : MeasurableSet A) (N : ℕ) (hN : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ j ∈ Finset.range N, ⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x ρ) ≤
      volume A ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (N * (4 * (1 / 2 + ρ) * ρ) + 8 * ρ ^ 2 * N ^ 2 * H N) ^ (1 / 2 : ℝ) := by
  set g : ℕ → E → ℝ≥0∞ := fun j x => volume (A ∩ tube (dir (Real.pi * j / N)) x ρ)
  have hsup : ∀ j ∈ Finset.range N, (⨆ x, volume (A ∩ tube (dir (Real.pi * j / N)) x ρ)) =
      ⨆ φ : ℕ → E, g j (φ j) := by
    intro j _
    exact ((Function.Surjective.iSup_comp (f := fun φ : ℕ → E => φ j)
      (fun x => ⟨fun _ => x, rfl⟩) (g j))).symm
  rw [Finset.sum_congr rfl hsup, ENNReal.finsetSum_iSup]
  · refine iSup_le fun φ => ?_
    have h1 := holder_sum A hA N (fun j => tube (dir (Real.pi * j / N)) (φ j) ρ)
      (fun j => measurableSet_tube _ _ _)
    refine h1.trans ?_
    gcongr
    calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          volume (tube (dir (Real.pi * j / N)) (φ j) ρ ∩ tube (dir (Real.pi * k / N)) (φ k) ρ)
        ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ENNReal.ofReal (w N ρ j k) := by
          gcongr with j hj k hk
          exact pair_le N hρ j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) _ _
      _ = ENNReal.ofReal (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, w N ρ j k) := by
          have hw : ∀ j k, 0 ≤ w N ρ j k := by
            intro j k; simp only [w]; split_ifs <;> positivity
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => hw j k]
          exact Finset.sum_congr rfl fun j _ =>
            (ENNReal.ofReal_sum_of_nonneg fun k _ => hw j k).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (sum_w_le N hN hρ)
  · intro φ ψ
    classical
    refine ⟨fun j => if g j (φ j) ≤ g j (ψ j) then ψ j else φ j, fun j => ?_⟩
    by_cases h : g j (φ j) ≤ g j (ψ j)
    · simp only [if_pos h]; exact ⟨h, le_rfl⟩
    · simp only [if_neg h]; exact ⟨le_rfl, (not_le.mp h).le⟩


lemma K_bound {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 0 < N)
    (hN5 : (N : ℝ) * δ ≤ 5) :
    (N * (4 * (1 / 2 + 2 * δ) * (2 * δ)) + 8 * (2 * δ) ^ 2 * N ^ 2 * H N) ^ (1 / 2 : ℝ) ≤
      (4100 + 400 / η) ^ (1 / 2 : ℝ) * δ ^ (-η) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hu0 : 0 ≤ (N : ℝ) * δ := by positivity
  have hH0 : 0 ≤ H N := Finset.sum_nonneg fun v _ => by positivity
  have hHle := H_le N
  -- log N ≤ log 5 + log (1/δ)
  have hlogN : Real.log N ≤ Real.log 5 + Real.log (1 / δ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log hNr
    rw [mul_one_div, le_div_iff₀ hδ]; exact hN5
  have hlog5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
  set P := δ ^ (-(2 * η))
  have hP1 : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hL : Real.log (1 / δ) ≤ P / (2 * η) := by
    have := Real.log_le_rpow_div (x := 1 / δ) (by positivity) (show 0 < 2 * η by linarith)
    rw [one_div, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le] at this
    rw [one_div]; exact this
  have hK : N * (4 * (1 / 2 + 2 * δ) * (2 * δ)) + 8 * (2 * δ) ^ 2 * N ^ 2 * H N ≤
      (4100 + 400 / η) * P := by
    have e : (N : ℝ) * (4 * (1 / 2 + 2 * δ) * (2 * δ)) + 8 * (2 * δ) ^ 2 * N ^ 2 * H N =
        (N * δ) * (4 + 16 * δ) + 32 * (N * δ) ^ 2 * H N := by ring
    rw [e]
    have h1 : (N * δ) * (4 + 16 * δ) ≤ 100 := by nlinarith
    have h2 : (N * δ) ^ 2 ≤ 25 := by nlinarith
    have h3 : 32 * (N * δ) ^ 2 * H N ≤ 800 * H N := by nlinarith
    have h4 : H N ≤ 5 + P / (2 * η) := by linarith
    have h5 : P / (2 * η) = (P / η) / 2 := by field_simp
    have h6 : 400 / η * P = 400 * (P / η) := by field_simp
    have h7 : 0 ≤ P / η := by positivity
    nlinarith
  have hK0 : 0 ≤ N * (4 * (1 / 2 + 2 * δ) * (2 * δ)) + 8 * (2 * δ) ^ 2 * N ^ 2 * H N := by
    positivity
  calc (N * (4 * (1 / 2 + 2 * δ) * (2 * δ)) + 8 * (2 * δ) ^ 2 * N ^ 2 * H N) ^ (1 / 2 : ℝ)
      ≤ ((4100 + 400 / η) * P) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hK0 hK (by norm_num)
    _ = (4100 + 400 / η) ^ (1 / 2 : ℝ) * δ ^ (-η) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le]
        congr 2; ring

end OMA.KakR4

open OMA.KakR4 MeasureTheory in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R4.H1 := by
  intro η hη
  have ha : 0 < 4100 + 400 / η := by have := div_pos (by norm_num : (0 : ℝ) < 400) hη; linarith
  refine ⟨16 * (4100 + 400 / η) ^ (1 / 2 : ℝ), mul_pos (by norm_num) (Real.rpow_pos_of_pos ha _),
    fun δ hδ hδ1 A hA _ => ?_⟩
  set N := ⌈4 / δ⌉₊ with hNdef
  have h4 : (4 / δ : ℝ) ≤ N := Nat.le_ceil _
  have hNpos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNδ : Real.pi / N ≤ δ := by
    rw [div_le_iff₀ hNr]
    rw [div_le_iff₀ hδ] at h4
    nlinarith [Real.pi_lt_four]
  have hN5 : (N : ℝ) * δ ≤ 5 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / δ by positivity)
    rw [← hNdef] at this
    have e : (4 / δ + 1) * δ = 4 + δ := by field_simp
    nlinarith
  have hs2 := sum_sup_le A hA N hNpos (show (0 : ℝ) ≤ 2 * δ by positivity)
  have h16 := mul_le_mul_of_nonneg_left hs2 (show (0 : ENNReal) ≤ 16 from bot_le)
  refine ((integral_le A hA hδ N hNpos hNδ).trans h16).trans ?_
  have hKb := K_bound hη hδ hδ1 N hNpos hN5
  have hK0 : 0 ≤ (N : ℝ) * (4 * (1 / 2 + 2 * δ) * (2 * δ)) + 8 * (2 * δ) ^ 2 * N ^ 2 * H N := by
    have : 0 ≤ H N := Finset.sum_nonneg fun v _ => by positivity
    positivity
  have hsig : 1 ≤ sig Set.univ ^ (1 - 1 / (2 : ℝ)) :=
    ENNReal.one_le_rpow one_le_sig_univ (by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg hK0 (by norm_num)]
  calc 16 * (volume A ^ (1 / 2 : ℝ) * ENNReal.ofReal
        ((N * (4 * (1 / 2 + 2 * δ) * (2 * δ)) + 8 * (2 * δ) ^ 2 * N ^ 2 * H N) ^ (1 / 2 : ℝ)))
      ≤ 16 * (volume A ^ (1 / 2 : ℝ) * ENNReal.ofReal ((4100 + 400 / η) ^ (1 / 2 : ℝ) * δ ^ (-η))) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply mul_le_mul_of_nonneg_left _ bot_le
        exact ENNReal.ofReal_le_ofReal hKb
    _ = ENNReal.ofReal (16 * (4100 + 400 / η) ^ (1 / 2 : ℝ) * δ ^ (-η)) * volume A ^ (1 / (2 : ℝ)) := by
        rw [show (16 : ℝ) * (4100 + 400 / η) ^ (1 / 2 : ℝ) * δ ^ (-η) =
            16 * ((4100 + 400 / η) ^ (1 / 2 : ℝ) * δ ^ (-η)) by ring,
          ENNReal.ofReal_mul (p := 16) (by norm_num), ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (16 * (4100 + 400 / η) ^ (1 / 2 : ℝ) * δ ^ (-η)) * volume A ^ (1 / (2 : ℝ)) *
        sig Set.univ ^ (1 - 1 / (2 : ℝ)) := le_mul_of_one_le_right' hsig
