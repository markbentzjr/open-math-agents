import OMAStatements.S_mo_322054
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_322054.main := by
  intro X Y _ _ _ _ _ _ n φ u pts h
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hxy : ∀ y, x ∉ Set.range (pts y) := fun y hy => hx (Set.mem_iUnion.mpr ⟨y, hy⟩)
  have htr : ∀ (y : Y) (f : C(X, ℂ)), ∑ j, φ f j j y = ∑ i, f (pts y i) := by
    intro y f
    have e := congrArg Matrix.trace (h y f)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp (u y).2,
      Matrix.one_mul, Matrix.trace_diagonal] at e
    simpa [Matrix.trace] using e
  have hg : ∀ y, ∃ g : C(X, ℝ), (∀ i, g (pts y i) = 0) ∧ g x = 1 ∧ ∀ x', 0 ≤ g x' := by
    intro y
    obtain ⟨g, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed
      (Set.finite_range (pts y)).isClosed (isClosed_singleton (x := x))
      (Set.disjoint_singleton_right.mpr (hxy y))
    exact ⟨g, fun i => h0 ⟨i, rfl⟩, h1 rfl, fun x' => (h01 x').1⟩
  choose g hg0 hg1 hgnn using hg
  have hT : ∀ y y', ∑ j, φ ⟨fun x' => ((g y x' : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (g y).continuous⟩ j j y'
        = ((∑ i, g y (pts y' i) : ℝ) : ℂ) := by
    intro y y'
    rw [htr]
    simp
  have hTc : ∀ y, Continuous fun y' => ∑ j, φ ⟨fun x' => ((g y x' : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (g y).continuous⟩ j j y' := fun y =>
    continuous_finset_sum _ fun j _ => (φ _ j j).continuous
  have hVo : ∀ y, IsOpen {y' | ‖∑ j, φ ⟨fun x' => ((g y x' : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (g y).continuous⟩ j j y'‖ < 1 / 2} := fun y =>
    isOpen_lt (hTc y).norm continuous_const
  have hVy : ∀ y, y ∈ {y' | ‖∑ j, φ ⟨fun x' => ((g y x' : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (g y).continuous⟩ j j y'‖ < 1 / 2} := by
    intro y
    show ‖∑ j, φ ⟨fun x' => ((g y x' : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (g y).continuous⟩ j j y‖ < 1 / 2
    rw [hT]
    simp [hg0]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hVo
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hVy y⟩)
  refine ⟨⋂ y ∈ t, {x' | 1 / 2 < g y x'}, ?_, ?_, ?_⟩
  · intro x' hx' hS
    obtain ⟨y', i, rfl⟩ := Set.mem_iUnion.mp hS
    obtain ⟨y, hyt, hyV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y'))
    have h1 : 1 / 2 < g y (pts y' i) := Set.mem_iInter₂.mp hx' y hyt
    have h2 : ‖∑ j, φ ⟨fun x' => ((g y x' : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (g y).continuous⟩ j j y'‖ < 1 / 2 := hyV
    rw [hT, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => hgnn y _)] at h2
    have h3 : g y (pts y' i) ≤ ∑ k, g y (pts y' k) :=
      Finset.single_le_sum (fun k _ => hgnn y _) (Finset.mem_univ i)
    linarith
  · exact isOpen_biInter_finset fun y _ => isOpen_lt continuous_const (g y).continuous
  · simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro y _
    rw [hg1]
    norm_num
