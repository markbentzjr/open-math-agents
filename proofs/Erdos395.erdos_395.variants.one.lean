import FormalConjectures.ErdosProblems.«395»

theorem OMA.solution : type_of% @Erdos395.erdos_395.variants.one := by
  rintro ⟨c, hc, h⟩
  let z : Fin 2 → ℂ := ![1, Complex.I]
  have k := h 2 (by decide) z (by intro i; fin_cases i <;> simp [z])
  have : Erdos395.signedSumCount z 1 = 0 :=
    (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun ε hε => by
      have hs (i) : (ε i : ℝ) ^ 2 = 1 := by exact_mod_cast sq_eq_one_iff.mpr (hε.1 i).symm
      have : ‖∑ i, (ε i : ℂ) * z i‖ ^ 2 = 2 := by
        dsimp [z]
        norm_num [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, ← sq, hs]
      nlinarith [norm_nonneg (∑ i, (ε i : ℂ) * z i), hε.2])).trans (Set.ncard_empty _)
  norm_num [this] at k
  linarith
