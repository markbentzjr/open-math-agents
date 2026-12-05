import OMAStatements.S_mo_481587

open OMA.S_mo_481587

/-- Every row of the matrix for P(4, 2) at x = -1/10 sums to 1 + 4x + 7x^2 = 67/100,
checked over injective functions `Fin 2 → Fin 4`. -/
theorem rowsum_fun : ∀ f : Fin 2 → Fin 4, Function.Injective f →
    ∑ g : Fin 2 → Fin 4, (if Function.Injective g then (-1 / 10 : ℚ) ^ hammingDist f g else 0) =
      67 / 100 := by
  decide +kernel

theorem rowsum_q (σ : Fin 2 ↪ Fin 4) :
    ∑ τ : Fin 2 ↪ Fin 4, (-1 / 10 : ℚ) ^ hammingDist (σ : Fin 2 → Fin 4) (τ : Fin 2 → Fin 4) =
      67 / 100 := by
  rw [← rowsum_fun σ σ.injective, ← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter Function.Injective) (p := Function.Injective) (by simp)]
  exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _).symm _ _ (fun _ => rfl)

/-- The all-ones vector is an eigenvector with eigenvalue 67/100. -/
theorem eig_mem : (67 / 100 : ℝ) ∈ eigs 4 2 (-1 / 10) := by
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Fin.castLEEmb (by norm_num))), ?_⟩
  funext σ
  have h := congrArg (fun q : ℚ => (q : ℝ)) (rowsum_q σ)
  push_cast at h
  simpa [Matrix.mulVec, dotProduct, kernel] using h

theorem f_le : f 4 2 (-1 / 10) ≤ 67 / 100 := by
  unfold f
  by_cases h : BddBelow (eigs 4 2 (-1 / 10))
  · exact csInf_le h eig_mem
  · rw [Real.sInf_of_not_bddBelow h]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_481587.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h 4 2 (by norm_num) (by norm_num) (-1 / 10) (by norm_num) (by norm_num)).2 eig_mem
    norm_num at this
  · have h2 := (h 4 3 (by norm_num) (by norm_num) (-1 / 10) (by norm_num) (by norm_num)).2
    norm_num at h2
    linarith [f_le]
