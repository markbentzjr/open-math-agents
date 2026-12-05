import OMAStatements.S_mo_265382

namespace OMA.P_mo_265382

open OMA.S_mo_265382

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K], ¬ IsGalois ℚ K →
      ∀ α β : K, IsIntegral ℤ α → IsConjRoot ℚ α β →
      IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ →
      (∃ b c : ℚ, minpoly ℚ α = Polynomial.X^4 + Polynomial.C b * Polynomial.X^2 + Polynomial.C c) →
      (β = α ∨ β = -α) ∧ Algebra.adjoin ℤ ({α, β} : Set K) = Algebra.adjoin ℤ {α} := by
  intro K _ _ _ hng α β _ hconj hgen ⟨b, c, hp⟩
  have ha := minpoly.aeval ℚ α
  have hb := hconj.aeval_eq_zero
  rw [hp] at ha hb
  simp at ha hb
  have hs : β = α ∨ β = -α := by
    by_contra! h
    have hd : α^2 - β^2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by intro hh; apply h.2; linear_combination hh) (sub_ne_zero.mpr (Ne.symm h.1))
    have hh : (α^2 - β^2) * (α^2 + β^2 + (b : K)) = 0 := by linear_combination ha - hb
    have hsum := (mul_eq_zero.mp hh).resolve_left hd
    have hb' : (b : K) = -(α^2 + β^2) := by linear_combination hsum
    have hc' : (c : K) = α^2 * β^2 := by rw [hb'] at ha; linear_combination ha
    have hf : ((minpoly ℚ α).map (algebraMap ℚ K)) =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (-α)) *
        (Polynomial.X - Polynomial.C β) * (Polynomial.X - Polynomial.C (-β)) := by
      rw [hp]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C]
      change Polynomial.X^4 + Polynomial.C (b : K) * Polynomial.X^2 + Polynomial.C (c : K) = _
      rw [hb', hc']
      simp only [map_neg, map_add, map_mul, map_pow]
      ring
    haveI : (minpoly ℚ α).IsSplittingField ℚ K := by
      apply isSplittingField_iff_intermediateField.mpr
      constructor
      · rw [hf]
        exact (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
          (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)
      · apply top_unique
        rw [← hgen]
        apply IntermediateField.adjoin.mono
        apply Set.singleton_subset_iff.mpr
        exact (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))).mpr
          (minpoly.aeval ℚ α)
    exact hng (isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField (minpoly ℚ α)⟩)
  refine ⟨hs, le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (by simp))⟩
  have hm : α ∈ Algebra.adjoin ℤ ({α} : Set K) := Algebra.subset_adjoin (by simp)
  rintro z (rfl | hz)
  · exact hm
  · obtain rfl : z = β := hz
    rcases hs with rfl | rfl
    · exact hm
    · exact (Algebra.adjoin ℤ {α}).neg_mem hm

end OMA.P_mo_265382

theorem OMA.solution : type_of% @OMA.S_mo_265382.main := OMA.P_mo_265382.main
