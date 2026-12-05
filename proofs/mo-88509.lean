import OMAStatements.S_mo_88509

open Matrix

private lemma rk_le (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (h : (A - Aᵀ).det ≠ 0) :
    Even m ∧ m ≤ 2 * A.rank := by
  refine ⟨Nat.not_odd_iff_even.mp fun ho => h ?_, ?_⟩
  · have ht : ((A - Aᵀ)ᵀ).det = (A - Aᵀ).det := det_transpose _
    rw [transpose_sub, transpose_transpose, ← neg_sub A Aᵀ, det_neg, Fintype.card_fin, ho.neg_one_pow] at ht
    linarith
  · have hm : (A - Aᵀ).rank = m := by
      rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)), Fintype.card_fin]
    have hadd : (A - Aᵀ).rank ≤ A.rank + (-Aᵀ).rank := by
      rw [sub_eq_add_neg]; unfold Matrix.rank; rw [mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    have hn : (-Aᵀ).rank ≤ A.rank := by
      rw [show -Aᵀ = Aᵀ * (-1) by simp, ← rank_transpose A]; exact rank_mul_le_left _ _
    omega

theorem OMA.solution : type_of% @OMA.S_mo_88509.main := ⟨rk_le, fun k => by
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := fromBlocks 0 1 0 0
  have hSS : (M - Mᵀ) * (M - Mᵀ) = -1 := by
    have hS : M - Mᵀ = fromBlocks 0 1 (-1) 0 := by ext (i | i) (j | j) <;> simp [M, one_apply, eq_comm]
    rw [hS, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp
  have hdM : (M - Mᵀ).det ≠ 0 := det_ne_zero_of_right_inverse (B := -(M - Mᵀ)) (by rw [Matrix.mul_neg, hSS, neg_neg])
  let e : Fin (k + k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
  let A := M.submatrix e e
  have hdA : (A - Aᵀ).det ≠ 0 := by
    rw [show A - Aᵀ = (M - Mᵀ).submatrix e e from rfl, det_submatrix_equiv_self]; exact hdM
  have hAA : A * A = 0 := by rw [show A * A = (M * M).submatrix e e from submatrix_mul_equiv M M e e e]; simp [M, fromBlocks_multiply]
  have h1 := rank_add_rank_le_card_of_mul_eq_zero hAA
  rw [Fintype.card_fin] at h1
  have h2 := (rk_le (k + k) A hdA).2
  exact ⟨A, hdA, by omega⟩⟩
