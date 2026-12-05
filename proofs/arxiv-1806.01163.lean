import OMAStatements.S_arxiv_1806_01163

open Filter Set OMA.S_arxiv_1806_01163
open scoped Topology RealInnerProductSpace

private theorem exposure_of_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {x p : E} (hp : p ∈ C) (hx : Nontrivial E → x ≠ p)
    (h : ∀ y ∈ C, ‖y - p‖ ^ 2 ≤ 2 * (⟪x - p, p⟫ - ⟪x - p, y⟫)) :
    ExposedProjection C x p := by
  refine ⟨hp, ?_, hx, ?_, ?_⟩
  · intro y hy
    have H := h y hy
    have hn := sq_nonneg ‖y - p‖
    rw [dist_eq_norm, dist_eq_norm]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    simp only [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm y p] at H hn ⊢
    linarith
  · intro y hy
    linarith [h y hy, sq_nonneg ‖y-p‖]
  · intro u hu hl
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hl (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have H := hN n hn
    rw [Real.dist_eq, abs_lt] at H
    rw [dist_eq_norm]
    nlinarith [h (u n) (hu n), H.1, norm_nonneg (u n-p)]

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_01163.main := by
  intro E _ _ _ A B hA hB kA kB _ _
  let s := A ×ˢ B
  have ks : IsCompact s := kA.prod kB
  let v (r : E × E) := r.1 + r.1 + r.2 + r.2
  let bad := ((fun r : E × E => r.1 - v r) '' s) ∪ ((fun r : E × E => r.2 - v r) '' s)
  have kb : IsCompact bad :=
    (ks.image (by dsimp [v]; fun_prop)).union (ks.image (by dsimp [v]; fun_prop))
  obtain ⟨b,hb⟩ : ∃ b : E, Nontrivial E → b ∉ bad := by
    by_cases hE : Nontrivial E
    · let := hE
      obtain ⟨b,hb⟩ := (ne_univ_iff_exists_notMem bad).mp kb.ne_univ
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (hE h).elim⟩
  let F (r : E × E) := ‖r.1‖ ^ 2 + ‖r.2‖ ^ 2 + 4 * ⟪r.1, r.2⟫ +
    2 * ⟪b,r.1+r.2⟫
  obtain ⟨⟨p,q⟩,hr,hm⟩ := ks.exists_isMaxOn (hA.prod hB) (f := F)
    (by dsimp [F]; fun_prop)
  let x := v (p,q) + b
  have hxp (hne : Nontrivial E) : x ≠ p := by
    intro he
    apply hb hne (Or.inl ⟨(p,q),hr,?_⟩)
    dsimp [x] at he
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using he.symm)
  have hxq (hne : Nontrivial E) : x ≠ q := by
    intro he
    apply hb hne (Or.inr ⟨(p,q),hr,?_⟩)
    dsimp [x] at he
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using he.symm)
  refine ⟨x,p,q,exposure_of_bound hr.1 hxp ?_,exposure_of_bound hr.2 hxq ?_⟩
  · intro y hy
    have H := hm (show (y,q) ∈ s from ⟨hy,hr.2⟩)
    dsimp [F] at H
    simp only [x, v, inner_add_left, inner_add_right, inner_sub_left, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_comm q y, real_inner_comm q p,
      real_inner_comm y p] at H ⊢
    linarith
  · intro y hy
    have H := hm (show (p,y) ∈ s from ⟨hr.1,hy⟩)
    dsimp [F] at H
    simp only [x, v, inner_add_left, inner_add_right, inner_sub_left, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_comm y q] at H ⊢
    linarith
