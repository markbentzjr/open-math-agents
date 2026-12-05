import OMAStatements.S_mo_332670

namespace OMA.P_mo_332670

open OMA.S_mo_332670

lemma dagger_coeff (v : LaurentPolynomial ℂ) (k : ℤ) :
    (dagger v).coeff k = star (v.coeff (-k)) := by
  simp [dagger, AddMonoidAlgebra.coe_mapRingHom]

lemma constant_nonneg (v : LaurentPolynomial ℂ) :
    0 ≤ ((dagger v * v).coeff 0).re := by
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  simp only [Finsupp.sum, Complex.re_sum, zero_add, dagger_coeff, neg_neg]
  apply Finset.sum_nonneg
  intro k _
  rw [mul_comm, Complex.star_def, Complex.mul_conj]
  simpa using Complex.normSq_nonneg (v.coeff k)

lemma square_positive (u : LaurentPolynomial ℂ) :
    RegularPositive (dagger u * u) := by
  intro v
  have h : dagger v * (dagger u * u) * v = dagger (u * v) * (u * v) := by
    simp only [dagger, map_mul]
    ring
  rw [h]
  exact constant_nonneg (u * v)

noncomputable def augmentation : LaurentPolynomial ℂ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ 1

lemma augmentation_pos {v : LaurentPolynomial ℂ}
    (hne : v ≠ 0) (h : PositiveCoefficients v) : 0 < (augmentation v).re := by
  classical
  have hs : v.coeff.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro hzero
    apply hne
    ext n
    simp [hzero]
  unfold augmentation
  rw [AddMonoidAlgebra.lift_apply']
  simp only [MonoidHom.one_apply, mul_one, Algebra.algebraMap_self_apply, Finsupp.sum, Complex.re_sum]
  exact Finset.sum_pos (fun k hk => (h k hk).1) hs

end OMA.P_mo_332670

open OMA.S_mo_332670 OMA.P_mo_332670

theorem OMA.solution : type_of% @OMA.S_mo_332670.main := by
  let u : LaurentPolynomial ℂ := 1 - LaurentPolynomial.T 1
  have h1 : (1 : LaurentPolynomial ℂ).coeff 1 = 0 := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    norm_num
  have hc : u.coeff 1 = -1 := by
    simp [u, h1]
  have hu : u ≠ 0 := by
    intro h
    simp [h] at hc
  have hdu : dagger u ≠ 0 := by
    intro h
    have he := congrArg (fun p : LaurentPolynomial ℂ => p.coeff (-1)) h
    simp [dagger_coeff, hc] at he
  have hau : augmentation u = 0 := by
    simp only [augmentation, u, map_sub, map_one, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, one_mul, sub_self]
  refine ⟨dagger u * u, mul_ne_zero hdu hu, square_positive u, ?_⟩
  intro b hb hp
  have hdb : dagger b ≠ 0 := by
    intro h
    apply hb
    ext k
    have hc := congrArg (fun p : LaurentPolynomial ℂ => p.coeff (-k)) h
    simpa [dagger_coeff] using hc
  have hpos := augmentation_pos (mul_ne_zero (mul_ne_zero hdb (mul_ne_zero hdu hu)) hb) hp
  simp [hau] at hpos
