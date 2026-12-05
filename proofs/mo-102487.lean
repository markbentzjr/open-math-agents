import OMAStatements.S_mo_102487

open Filter Topology OMA.S_mo_102487

private theorem convolution_iff_zero :
    ∀ {G : Type*} [AddCommGroup G] [Infinite G] {n : ℕ}
        (a b : Fin n → G → ℂ), SquareSummable a → SquareSummable b →
      ((∃ f : G → ℂ, ∀ x y, kernel a b x y = f (x - y)) ↔
        ∀ x y, kernel a b x y = 0) := by
  intro G _ _ n a b ha hb
  have tend (v : G → ℂ) (hv : Summable fun x => ‖v x‖ ^ 2) :
      Tendsto v cofinite (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv.tendsto_cofinite_zero (ε ^ 2)
      (pow_pos hε 2)] with x hx
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hx
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hx
  constructor
  · rintro ⟨f, hf⟩ x y
    have hlim : Tendsto (fun t : G => kernel a b (x + t) (y + t)) cofinite (𝓝 0) := by
      unfold kernel
      have hlim := tendsto_finsetSum Finset.univ (fun i _ =>
        ((tend (a i) (ha i)).comp (add_right_injective x).tendsto_cofinite).mul
          ((tend (b i) (hb i)).comp (add_right_injective y).tendsto_cofinite))
      simpa [Function.comp_def] using hlim
    have hc : (fun t : G => kernel a b (x + t) (y + t)) = fun _ => kernel a b x y := by
      funext t
      rw [hf, hf, add_sub_add_right_eq_sub]
    rw [hc] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  · exact fun h => ⟨0, fun x y => h x y⟩

theorem OMA.solution : type_of% @OMA.S_mo_102487.main := by
  refine ⟨@convolution_iff_zero, ?_⟩
  let a : Fin 1 → ℤ → ℂ := fun _ x => if x = 0 then 1 else 0
  have ha : SquareSummable a := by
    intro i
    refine summable_of_ne_finset_zero (s := {0}) fun x hx => ?_
    have hx' : x ≠ 0 := by simpa using hx
    simp [a, hx']
  refine ⟨a, ha, fun h => ?_⟩
  have hz := (convolution_iff_zero a a ha ha).mp h 0 0
  simp [kernel, a] at hz
