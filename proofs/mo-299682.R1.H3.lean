import OMAReductions.R_mo_299682_R1
open OMA.S_mo_299682
open Polynomial
open scoped LaurentPolynomial

namespace OMA.HyperellipticEndomorphisms

noncomputable section

private theorem poly_left_inj : Function.Injective (Polynomial.toLaurentAlg (R := ℂ)) :=
  Polynomial.toLaurent_injective

private theorem poly_right_inj : Function.Injective reverseChart :=
  LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective

private theorem scale_ranges (r : P →ₐ[ℂ] L) (a b : ℤ) (u : L) :
    LaurentPolynomial.T a * u ∈
      ((LinearMap.mulLeft ℂ (LaurentPolynomial.T (a+b))).comp r.toLinearMap).range ↔
    u ∈ ((LinearMap.mulLeft ℂ (LaurentPolynomial.T b)).comp r.toLinearMap).range := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p, ?_⟩
    change LaurentPolynomial.T (a+b) * r p = LaurentPolynomial.T a * u at hp
    rw [LaurentPolynomial.T_add, mul_assoc] at hp
    exact mul_left_cancel₀ (LaurentPolynomial.isUnit_T a).ne_zero hp
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    change LaurentPolynomial.T b * r p = u at hp
    change LaurentPolynomial.T (a+b) * r p = LaurentPolynomial.T a * u
    rw [LaurentPolynomial.T_add, mul_assoc, hp]

private def parScale (i j : Index) : Lˣ :=
  if i = 1 ∧ j = 0 then (LaurentPolynomial.isUnit_T (-1)).unit else 1

private def parIso : ChartIso downParF downParG := by
  let e : EndMatrix L ≃ₗ[L] EndMatrix L :=
    { toFun := fun M i j => (parScale i j : L) * M i j
      invFun := fun M i j => (↑((parScale i j)⁻¹) : L) * M i j
      left_inv := by intro M; funext i j; simp [← mul_assoc]
      right_inv := by intro M; funext i j; simp [← mul_assoc]
      map_add' := by intro a b; funext i j; simp [mul_add]
      map_smul' := by intro c a; funext i j; simp; ring }
  refine ⟨e, ?_, ?_⟩
  · intro v
    simp only [downParF,downParG,downLattice,Submodule.mem_iInf,Submodule.mem_comap]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases hij : i = 1 ∧ j = 0
    · simpa [e,parScale,hij,leftBase] using scale_ranges Polynomial.toLaurentAlg (-1) 1 (v i j)
    · simp [e,parScale,hij]
  · intro v
    simp only [downParF,downParG,downLattice,Submodule.mem_iInf,Submodule.mem_comap]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases hij : i = 1 ∧ j = 0
    · simpa [e,parScale,hij,rightBase] using scale_ranges reverseChart (-1) 0 (v i j)
    · simp [e,parScale,hij]

private theorem flag_condition (r : P →ₐ[ℂ] L) (hr : Function.Injective r)
    (a : ℤ) (ha : r X = LaurentPolynomial.T a) (p : P) :
    r p ∈ ((LinearMap.mulLeft ℂ (LaurentPolynomial.T a)).comp r.toLinearMap).range ↔
      p.coeff 0 = 0 := by
  rw [← Polynomial.X_dvd_iff]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b, hr ?_⟩
    change LaurentPolynomial.T a * r b = r p at hb
    rw [map_mul,ha,hb]
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_⟩
    change LaurentPolynomial.T a * r b = r (X*b)
    rw [map_mul,ha]

end

end OMA.HyperellipticEndomorphisms

-- Step H3 of mo-299682.R1: the parabolic chart isomorphism is the accepted proof's `parIso`; the two flag
-- iff's are `flag_condition` at the two charts, exactly as in the accepted proof's final assembly.
open OMA.HyperellipticEndomorphisms
theorem OMA.solution : OMA.R_mo_299682_R1.H3 :=
  ⟨⟨parIso⟩, flag_condition _ poly_left_inj _ (by simp),
    flag_condition _ poly_right_inj _ (by simp [reverseChart])⟩
