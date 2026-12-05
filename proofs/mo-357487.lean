import OMAStatements.S_mo_357487

namespace OMA.P_mo_357487

/-- Cost `x₀²`, independent of the parameter. -/
def f (_p : ℝ) (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2

/-- Constraint `(x₀ - 2 - p x₁)² - 1 ≤ 0`. -/
def g (p : ℝ) (x : Fin 2 → ℝ) : ℝ := (x 0 - 2 - p * x 1) ^ 2 - 1

lemma sq_aff_convex (L : (Fin 2 → ℝ) → ℝ) (c : ℝ)
    (hL : ∀ (x y : Fin 2 → ℝ) (a b : ℝ), a + b = 1 → L (a • x + b • y) = a * L x + b * L y) :
    ConvexOn ℝ Set.univ (fun x => L x ^ 2 - c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [hL x y a b hab]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (L x - L y), mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L x - L y))]

end OMA.P_mo_357487

open OMA.P_mo_357487 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357487.main) := by
  intro h
  have hf : ∀ p, ConvexOn ℝ Set.univ (f p) := by
    intro p
    have := sq_aff_convex (fun x => x 0) 0 (by intro x y a b _; simp)
    have e : f p = fun x => x 0 ^ 2 - 0 := by funext x; simp [f]
    rw [e]; exact this
  have hg : ∀ p, ConvexOn ℝ Set.univ (g p) := by
    intro p
    have := sq_aff_convex (fun x => x 0 - 2 - p * x 1) 1 (by
      intro x y a b hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring)
    exact this
  have hmin : ∀ p, ∃ x, g p x ≤ 0 ∧ ∀ y, g p y ≤ 0 → f p x ≤ f p y := by
    intro p
    by_cases hp : p = 0
    · subst hp
      refine ⟨![1, 0], by norm_num [g], ?_⟩
      intro y hy
      simp only [g, zero_mul, sub_zero] at hy
      simp only [f, Matrix.cons_val_zero]
      nlinarith [sq_nonneg (y 0 - 1)]
    · refine ⟨![0, -2 / p], ?_, ?_⟩
      · simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        norm_num
      · intro y _
        simp only [f, Matrix.cons_val_zero]
        nlinarith [sq_nonneg (y 0)]
  obtain ⟨xs, hc, hxs⟩ := h 2 f g (by unfold f; fun_prop) (by unfold g; fun_prop) hf hg hmin
  -- for `p ≠ 0` the first coordinate of any minimizer is `0`
  have hzero : ∀ p : ℝ, p ≠ 0 → xs p 0 = 0 := by
    intro p hp
    have hfeas : g p ![0, -2 / p] ≤ 0 := by
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      norm_num
    have := (hxs p).2 _ hfeas
    simp only [f, Matrix.cons_val_zero] at this
    nlinarith [sq_nonneg (xs p 0)]
  -- at `p = 0` the first coordinate is at least `1`
  have hone : 1 ≤ xs 0 0 := by
    have := (hxs 0).1
    simp only [g, zero_mul, sub_zero] at this
    nlinarith [sq_nonneg (xs 0 0 - 2)]
  have hc0 : Continuous fun p => xs p 0 := (continuous_apply 0).comp hc
  have hlim : Filter.Tendsto (fun p => xs p 0) (nhdsWithin 0 {0}ᶜ) (nhds (xs 0 0)) :=
    (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : (fun p => xs p 0) =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => (0 : ℝ) :=
    eventually_nhdsWithin_of_forall fun p hp => hzero p hp
  have h0 : xs 0 0 = 0 :=
    tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  linarith
