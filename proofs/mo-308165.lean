import OMAStatements.S_mo_308165

open MvPolynomial Polynomial

namespace OMA_mo_308165_proof

private abbrev K := Polynomial (ZMod 2)

private noncomputable def fPoly : MvPolynomial (Fin 1) K :=
  MvPolynomial.C (Polynomial.X : K) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0

private lemma pderiv_fPoly : MvPolynomial.pderiv 0 fPoly = 1 := by
  rw [fPoly, map_add, pderiv_X_self, Derivation.leibniz, pderiv_C, smul_zero, add_zero]
  rw [sq, Derivation.leibniz, pderiv_X_self]
  simp only [smul_eq_mul, mul_one]
  have h2z : (2 : ZMod 2) = 0 := rfl
  have h2k : (2 : K) = 0 := by
    rw [← map_ofNat Polynomial.C 2, h2z, map_zero]
  have h2mv : (2 : MvPolynomial (Fin 1) K) = 0 := by
    rw [← map_ofNat MvPolynomial.C 2, h2k, map_zero]
  rw [← two_mul, h2mv, zero_mul, mul_zero, zero_add]

private lemma leadingCoeff_g :
    (Polynomial.C (Polynomial.X : K) * (Polynomial.X : Polynomial K) ^ 2 +
      (Polynomial.X : Polynomial K)).leadingCoeff = (Polynomial.X : K) := by
  have ht : (Polynomial.X : K) ≠ 0 := Polynomial.X_ne_zero
  have hlt : (Polynomial.X : Polynomial K).natDegree <
      (Polynomial.C (Polynomial.X : K) * (Polynomial.X : Polynomial K) ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_C_mul ht, Polynomial.natDegree_X_pow]
    omega
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt)]
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow,
    mul_one]

private lemma not_finite :
    ¬ Module.Finite K
      (MvPolynomial (Fin 1) K ⧸ Ideal.span (Set.range (fun _ : Fin 1 => fPoly))) := by
  intro hfin
  let I : Ideal (MvPolynomial (Fin 1) K) := Ideal.span (Set.range (fun _ : Fin 1 => fPoly))
  let xbar : MvPolynomial (Fin 1) K ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  have hint : IsIntegral K xbar := (Algebra.IsIntegral.of_finite K (MvPolynomial (Fin 1) K ⧸ I)).isIntegral xbar
  rcases hint with ⟨P, hPmonic, hPzero⟩
  have hcomp : Polynomial.aeval xbar P =
      Ideal.Quotient.mk I (Polynomial.aeval (MvPolynomial.X 0) P) :=
    Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K I) (MvPolynomial.X 0) P
  change Polynomial.aeval xbar P = 0 at hPzero
  rw [hcomp] at hPzero
  have hmem : Polynomial.aeval (MvPolynomial.X 0) P ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hPzero
  have hrange : Set.range (fun _ : Fin 1 => fPoly) = {fPoly} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff, exists_const, eq_comm]
  have hI : I = Ideal.span {fPoly} := by
    dsimp only [I]
    rw [hrange]
  rw [hI, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  let φ : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial K))
  have hφP : φ (Polynomial.aeval (MvPolynomial.X 0) P) = P := by
    rw [← Polynomial.aeval_algHom_apply φ (MvPolynomial.X 0) P]
    simp only [φ, MvPolynomial.aeval_X, Polynomial.aeval_X_left, AlgHom.id_apply]
  have hφf : φ fPoly =
      Polynomial.C (Polynomial.X : K) * (Polynomial.X : Polynomial K) ^ 2 +
        (Polynomial.X : Polynomial K) := by
    simp only [φ, fPoly, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq]
  have hmul : P = (Polynomial.C (Polynomial.X : K) * (Polynomial.X : Polynomial K) ^ 2 +
      (Polynomial.X : Polynomial K)) * φ q := by
    have := congrArg φ hq
    rw [hφP, map_mul, hφf] at this
    exact this
  have hlc : (1 : K) = (Polynomial.X : K) * (φ q).leadingCoeff := by
    have h1 := hPmonic.leadingCoeff
    rw [hmul, Polynomial.leadingCoeff_mul, leadingCoeff_g] at h1
    exact h1.symm
  have hev := congrArg (Polynomial.eval (0 : ZMod 2)) hlc
  simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
  exact one_ne_zero hev

end OMA_mo_308165_proof

theorem OMA.solution : type_of% @OMA.S_mo_308165.main := by
  refine ⟨OMA_mo_308165_proof.K, inferInstance, inferInstance, 1,
    fun _ => OMA_mo_308165_proof.fPoly, ?_, OMA_mo_308165_proof.not_finite⟩
  simp only [Matrix.det_fin_one, Matrix.of_apply, OMA_mo_308165_proof.pderiv_fPoly]
