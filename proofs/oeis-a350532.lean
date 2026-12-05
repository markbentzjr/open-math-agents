import OMAStatements.S_oeis_a350532

open OMA.S_oeis_a350532 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a350532.main) := fun H => by
  have hc : ∀ j, ((X + 1) ^ 15 : (ZMod 2)[X]).coeff j = if j < 16 then 1 else 0 := fun j => by
    rw [coeff_X_add_one_pow]; split_ifs with h
    · interval_cases j <;> rfl
    · simp [Nat.choose_eq_zero_of_lt (by omega : 15 < j)]
  have hs : ((X + 1) ^ 15 : (ZMod 2)[X]).support = Finset.range 16 := by
    ext j; simp [hc]
  refine absurd ((H.1 15).1 ?_).1 (by norm_num)
  unfold T; rw [Set.ncard_eq_one]; refine ⟨(X + 1) ^ 15, ?_⟩; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hpd, hpc, -⟩
    have hps : p.support = Finset.range 16 := Finset.eq_of_subset_of_card_le (by simpa [hpd] using supp_subset_range_natDegree_succ (p := p)) (by simp [hpc])
    ext j; rw [hc]
    have := congrArg (j ∈ ·) hps; simp at this
    split_ifs with h
    · exact Fin.eq_one_of_ne_zero _ (this.2 h)
    · simp_all
  · rintro rfl
    exact ⟨pow_ne_zero _ (X_add_C_ne_zero 1), by rw [natDegree_pow, ← C_1, natDegree_X_add_C], by simp [hs], (X + 1) ^ 5, 3, by norm_num, by ring⟩
