import FormalConjectures.Paper.KaplanskyUInvariant

/-! Kaplansky's proof that no field of characteristic ≠ 2 has u-invariant 5. -/

open QuadraticMap QuadraticForm LinearMap.BilinForm LinearMap Module Matrix

theorem OMA.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.not_five := by
  rintro ⟨F, _, _, hmax, hub⟩
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hmax
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  have h6 : 6 ∉ anisotropicDims F := fun h => by have := hub h; omega
  let B : LinearMap.BilinForm F _ := associated (R := F) Q
  have hsymm := QuadraticForm.associated_isSymm F Q
  have hdet_u (u : Basis (Fin 5) F _) (hu : B.IsOrthoᵢ u) : (toMatrix u B).det = ∏ i, Q (u i) := by
    rw [← det_diagonal]; congr 1; ext i j; rcases eq_or_ne i j with rfl | h
    · simp [B, associated_eq_self_apply]
    · simp [hu h, h]
  have hrep (u : Basis (Fin 5) F _) (hu : B.IsOrthoᵢ u) y :=
    DFunLike.congr_fun (Q.basisRepr_eq_of_iIsOrtho u hu) y
  have hne (u : Basis (Fin 5) F _) i : Q (u i) ≠ 0 := fun h => u.ne_zero i (hQ _ h)
  obtain ⟨b, hb⟩ := finrank_fin_fun F ▸ exists_orthogonal_basis hsymm
  set d := ∏ i : Fin 5, Q (b i)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne b i
  have ⟨z, hz, hQz⟩ : ∃ z, z ≠ 0 ∧ weightedSumSquares F (Fin.cons (-d) (Q ∘ b)) z = 0 := by
    by_contra! h
    exact h6 (mem_anisotropicDims_iff.mpr ⟨_, fun x hx => by_contra (h x · hx)⟩)
  set x₀ := b.equivFun.symm (Fin.tail z)
  have hQx : Q x₀ = d * (z 0 * z 0) := (hrep b hb _).trans <| by
    rw [weightedSumSquares_apply, Fin.sum_univ_succ] at hQz
    simpa [weightedSumSquares_apply, Fin.tail] using eq_neg_of_add_eq_zero_right hQz
  have hz0 : z 0 ≠ 0 := fun h0 => hz <| funext <| Fin.cases h0 <| congr_fun <|
    b.equivFun.symm.map_eq_zero_iff.mp <| hQ x₀ (by simp [hQx, h0])
  have hx₀ : B x₀ x₀ ≠ 0 := by rw [associated_eq_self_apply, hQx]; simp [hd, hz0]
  have hW : finrank F (ker (B x₀)) = 4 := by
    have h := finrank_range_add_finrank_ker (B x₀)
    rw [range_eq_top.mpr fun r => ⟨(r / B x₀ x₀) • x₀, by simp [div_mul_cancel₀ _ hx₀]⟩] at h
    simp at h; omega
  obtain ⟨c', hc'⟩ := hW ▸ exists_orthogonal_basis (hsymm.domRestrict (ker (B x₀)))
  let c : Basis (Fin 5) F _ := Basis.mkFinCons x₀ c'
    (fun a x hx h => by simpa [mem_ker.mp hx, hx₀] using congrArg (B x₀) h)
    (fun x => ⟨-B x₀ x / B x₀ x₀, by simp [div_mul_cancel₀ _ hx₀]⟩)
  have hc : B.IsOrthoᵢ c := by
    rw [Basis.coe_mkFinCons]; intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro h
    · exact (h rfl).elim
    · exact (c' _).2
    · exact hsymm.isRefl _ _ (c' _).2
    · exact hc' (ne_of_apply_ne _ h)
  have hc0 : c 0 = x₀ := by simp [c]
  have hdet := congrArg det (toMatrix_mul_basis_toMatrix b c B)
  rw [det_mul, det_mul, det_transpose, hdet_u b hb, hdet_u c hc] at hdet
  conv_rhs at hdet => rw [Fin.prod_univ_five, hc0, hQx]
  set q := fun i => Q (c i)
  set s := (b.toMatrix c).det / z 0
  have hs : q 1 * q 2 * q 3 * q 4 = s ^ 2 := by
    dsimp [s]; field_simp [hz0]; exact mul_left_cancel₀ hd (by linear_combination -hdet)
  have hs0 : s ≠ 0 := fun h => by simp [h, q, hne c] at hs
  set u := q 2 / q 1; set v := q 3 / q 1; set k := q 0 / q 1
  have h5 (a b' g e t : F)
      (hz : a ^ 2 + u * b' ^ 2 + v * g ^ 2 + u * v * e ^ 2 + k * t ^ 2 = 0) :
      a = 0 ∧ b' = 0 ∧ g = 0 ∧ e = 0 ∧ t = 0 := by
    have hq1 : q 1 ≠ 0 := hne c 1
    have h := congr_fun <| c.equivFun.symm.map_eq_zero_iff.mp <| hQ _ <| (hrep c hc
        ![t, a, b', g, e * (q 2 * q 3 / s)]).trans <| by
      simp [weightedSumSquares_apply, Fin.sum_univ_five]
      simp only [u, v, k] at hz
      field_simp [hq1] at hz
      field_simp [hs0]
      exact mul_left_cancel₀ hq1 (by linear_combination s ^ 2 * hz + e ^ 2 * q 2 * q 3 * hs)
    exact ⟨h 1, h 2, h 3, by simpa [q, hne c 2, hne c 3, hs0] using h 4, h 0⟩
  refine h6 <| mem_anisotropicDims_iff.mpr
    ⟨weightedSumSquares F ![1, u, v, u * v, k, k * u], fun x hx => ?_⟩
  simp [weightedSumSquares_apply, Fin.sum_univ_six, Fin.isValue] at hx
  by_cases hN : x 4 ^ 2 + u * x 5 ^ 2 = 0
  · obtain ⟨h4, h5', -⟩ := h5 (x 4) (x 5) 0 0 0 (by linear_combination hN)
    obtain ⟨h0, h1, h2, h3, -⟩ := h5 (x 0) (x 1) (x 2) (x 3) 0
      (by simp [h4, h5'] at hx; linear_combination hx)
    ext i; fin_cases i <;> assumption
  · exact absurd (h5 (x 0 * x 4 - u * x 1 * x 5) (x 0 * x 5 + x 1 * x 4)
      (x 2 * x 4 - u * x 3 * x 5) (x 2 * x 5 + x 3 * x 4) (x 4 ^ 2 + u * x 5 ^ 2)
      (by linear_combination (x 4 ^ 2 + u * x 5 ^ 2) * hx)).2.2.2.2 hN
