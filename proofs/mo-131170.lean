import OMAStatements.S_mo_131170

/-!
Disproof for mo-131170. Take the polynomial ring over the integers in no variables, with its
grading by degree, and A = 0. Every homogeneous element of positive degree is 0, so there is no
relevant prime. Hence 1 vanishes at every point of V(A), and I(V(A)) contains 1, while A does not.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131170.main) := by
  intro h
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule Empty ℤ) := MvPolynomial.gradedAlgebra
  have hrad : ((⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule Empty ℤ)).toIdeal).radical =
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule Empty ℤ)).toIdeal := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.radical_bot_of_isReduced
  have heq := h (MvPolynomial Empty ℤ) (MvPolynomial.homogeneousSubmodule Empty ℤ) ⊥ hrad
  have h1 : (1 : MvPolynomial Empty ℤ) ∈
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule Empty ℤ)).toIdeal := by
    rw [← heq]
    refine Ideal.subset_span ⟨⟨0, SetLike.one_mem_graded _⟩, ?_⟩
    rintro P - ⟨i, y, hi, hy, hyP⟩ -
    exfalso
    apply hyP
    have hy' : y.IsHomogeneous i := hy
    have hc : y.coeff 0 = 0 := hy'.coeff_eq_zero (d := 0) (by simpa using hi.ne)
    rw [MvPolynomial.eq_C_of_isEmpty y, hc, map_zero]
    exact zero_mem _
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h1
  exact one_ne_zero h1
