import OMAReductions.R_mo_299682_R1
import Mathlib
open OMA.S_mo_299682
open Polynomial
open scoped LaurentPolynomial

namespace OMA.HyperellipticEndomorphisms

noncomputable section

private def embed (r : P →ₐ[ℂ] L) : P →+* Cₒ :=
  (algebraMap L Cₒ).comp r.toRingHom

private theorem chart_coordinates (r : P →ₐ[ℂ] L) (n : ℤ) (p q : P) :
    chartLineMap r n (p, q) = embed r p + embed r q * (transition n * odd) := by
  apply QuadraticAlgebra.ext <;>
    simp [chartLineMap, embed, transition, odd, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;> ring

private theorem transition_add (a b : ℤ) : transition a * transition b = transition (a+b) := by
  rw [transition, transition, transition, ← QuadraticAlgebra.C_mul, ← LaurentPolynomial.T_add]

private theorem trans_zero : transition 0 = 1 := by
  simp [transition, LaurentPolynomial.T_zero, QuadraticAlgebra.C_one]

private theorem local_data (r : P →ₐ[ℂ] L) (n : ℤ) (m : P) (x y u : Cₒ)
    (hx : x = embed r X) (hy : y = transition n * odd)
    (hu : u = transition (n - (if n = 0 then 1 else -1)) * odd)
    (hxu : x * u = y) (hyu : y * u = embed r m) :
    let S := (chartLineMap r n).range
    let T := (chartLineMap r (n - (if n = 0 then 1 else -1))).range
    S ≤ T ∧
    (∀ a ∈ S, ∀ b ∈ T, a * b ∈ T) ∧
    (∀ b, b ∈ T ↔ ∃ a c, a ∈ S ∧ c ∈ S ∧ b = a + c * u) := by
  let k : ℤ := n - (if n = 0 then 1 else -1)
  have Y (p q : P) : chartLineMap r n (p,q) = embed r p + embed r q * y := by
    rw [hy, chart_coordinates]
  have U (p q : P) : chartLineMap r k (p,q) = embed r p + embed r q * u := by
    rw [hu, chart_coordinates]
  have inc : (chartLineMap r n).range ≤ (chartLineMap r k).range := by
    rintro a ⟨⟨p,q⟩,rfl⟩
    refine ⟨(p,q*X), ?_⟩
    rw [Y, U, map_mul, ← hx, mul_assoc, hxu]
  have mul_closed : ∀ a ∈ (chartLineMap r n).range,
      ∀ b ∈ (chartLineMap r k).range, a*b ∈ (chartLineMap r k).range := by
    rintro a ⟨⟨p,q⟩,rfl⟩ b ⟨⟨c,d⟩,rfl⟩
    refine ⟨(p*c + q*d*m, p*d + q*c*X), ?_⟩
    rw [U, Y, U]
    simp only [map_add, map_mul, ← hx]
    calc
      _ = embed r p * embed r c + embed r q * embed r d * (y * u) +
          (embed r p * embed r d + embed r q * embed r c * x) * u := by rw [hyu]
      _ = _ := by rw [add_mul, mul_assoc (embed r q * embed r c) x u, hxu]; ring
  refine ⟨inc, mul_closed, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨p,q⟩,rfl⟩
    exact ⟨embed r p, embed r q, ⟨(p,0), by simp [Y]⟩,
      ⟨(q,0),by simp [Y]⟩, U p q⟩
  · rintro ⟨a,c,ha,hc,rfl⟩
    exact Submodule.add_mem _ (inc ha) (mul_closed c hc u ⟨(0,1),by simp [U]⟩)

private theorem coord_injective (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (n : ℤ) :
    Function.Injective (chartLineMap r n) := by
  rintro ⟨p,q⟩ ⟨a,b⟩ he
  apply Prod.ext
  · exact hr (congrArg QuadraticAlgebra.re he)
  · apply hr
    have h := congrArg QuadraticAlgebra.im he
    change LaurentPolynomial.T n * r q = LaurentPolynomial.T n * r b at h
    have h' := congrArg (LaurentPolynomial.T (-n) * ·) h
    rw [← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul, one_mul] at h'
    exact h'

private def modLinear (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (k : ℤ) :
    (P × P) ≃ₗ[ℂ] (chartLineMap r k).range :=
  LinearEquiv.ofInjective _ (coord_injective r hr k)

private def residueCoord (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (k : ℤ) :
    (chartLineMap r k).range →ₗ[ℂ] ℂ :=
  (Polynomial.lcoeff ℂ 0).comp ((LinearMap.snd ℂ P P).comp
    (modLinear r hr k).symm.toLinearMap)

private theorem residue_value (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (k : ℤ) (p q : P) :
    residueCoord r hr k (modLinear r hr k (p,q)) = q.coeff 0 := by
  change ((modLinear r hr k).symm (modLinear r hr k (p,q))).2.coeff 0 = _
  rw [LinearEquiv.symm_apply_apply]

private def branch_data (r : P →ₐ[ℂ] L) (hr : Function.Injective r)
    (n k : ℤ) (m : P) (x y : Cₒ) (hm : m.coeff 0 ≠ 0)
    (inc : ∀ p q, chartLineMap r n (p,q) = chartLineMap r k (p,X*q))
    (hx : ∀ p q, x * chartLineMap r k (p,q) = chartLineMap r k (X*p,X*q))
    (hy : ∀ p q, y * chartLineMap r k (p,q) = chartLineMap r k (m*q,X*p)) :
    BranchQuotient (chartLineMap r n).range (chartLineMap r k).range x y := by
  let e := modLinear r hr k
  have ec (p q : P) : (e (p,q) : Cₒ) = chartLineMap r k (p,q) := rfl
  have sum (p q a b : P) :
      chartLineMap r k (p,q) + chartLineMap r k (a,b) =
        chartLineMap r k (p+a,q+b) := by rw [← map_add]; rfl
  refine ⟨residueCoord r hr k, ?_, ?_, ?_, residueCoord r hr k, ?_, rfl, ?_⟩
  · intro c
    exact ⟨e (0,Polynomial.C c), by simp [e, residue_value]⟩
  · intro v
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    rw [residue_value, ec]
    constructor
    · intro hq
      obtain ⟨a,ha⟩ := Polynomial.X_dvd_iff.mpr hq
      exact ⟨(p,a), by rw [inc, ← ha]⟩
    · rintro ⟨⟨a,b⟩,hh⟩
      rw [inc] at hh
      have hn := congrArg Prod.snd (coord_injective r hr k hh)
      change X*b = q at hn
      rw [← hn]
      simp
  · intro v a ha hmem
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    rcases ha with rfl | rfl
    · have eq : (⟨_,hmem⟩ : (chartLineMap r k).range) = e (X*p,X*q) :=
        Subtype.ext (hx p q)
      rw [eq, residue_value]
      simp
    · have eq : (⟨_,hmem⟩ : (chartLineMap r k).range) = e (m*q,X*p) :=
        Subtype.ext (hy p q)
      rw [eq, residue_value]
      simp
  · intro v
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    rw [residue_value, ec]
    constructor
    · intro hq
      obtain ⟨b,hb⟩ := Polynomial.X_dvd_iff.mpr hq
      let c := Polynomial.C (p.coeff 0 / m.coeff 0)
      have hc : (p - m*c).coeff 0 = 0 := by
        simp [c, Polynomial.coeff_mul]
        field_simp <;> ring
      obtain ⟨a,ha⟩ := Polynomial.X_dvd_iff.mpr hc
      refine ⟨_,_,(e (a,b)).property,(e (0,c)).property,?_⟩
      rw [ec, ec, hx, hy, sum, mul_zero, add_zero, ← hb]
      congr 1
      apply Prod.ext
      · change p = X * a + m * c
        linear_combination ha
      · rfl
    · rintro ⟨a,b,ha,hb,he⟩
      obtain ⟨⟨p₁,q₁⟩,rfl⟩ := ha
      obtain ⟨⟨p₂,q₂⟩,rfl⟩ := hb
      rw [hx, hy, sum] at he
      have hn := congrArg Prod.snd (coord_injective r hr k he)
      change q = X*q₁ + X*p₂ at hn
      rw [hn]
      simp
  · intro v hp
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    have he : (⟨deck (e (p,q)),hp⟩ : (chartLineMap r k).range) = e (p,-q) := by
      apply Subtype.ext
      change deck (chartLineMap r k (p,q)) = chartLineMap r k (p,-q)
      apply QuadraticAlgebra.ext <;> simp [deck, chartLineMap]
    rw [he, residue_value, residue_value]
    simp

private theorem embed_left_X : embed Polynomial.toLaurentAlg X = transition 1 := by
  simp [embed, transition]

private theorem embed_right_X : embed reverseChart X = transition (-1) := by
  simp [embed, reverseChart, transition]

private theorem odd_sq : odd * odd = QuadraticAlgebra.C h := by
  apply QuadraticAlgebra.ext <;> simp [odd, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem left_xy : transition 1 * (transition (-1) * odd) = odd := by
  rw [← mul_assoc, transition_add, show (1 : ℤ) + -1 = 0 by decide, trans_zero, one_mul]

private theorem right_xy : transition (-1) * (transition (-2) * odd) = transition (-3) * odd := by
  rw [← mul_assoc, transition_add]
  rfl

private theorem left_yu : odd * (transition (-1) * odd) =
    embed Polynomial.toLaurentAlg (X ^ 4 - 1) := by
  rw [mul_left_comm, odd_sq]
  change QuadraticAlgebra.C (LaurentPolynomial.T (-1)) * QuadraticAlgebra.C h = _
  rw [← QuadraticAlgebra.C_mul]
  congr 1
  rw [h, mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

private theorem right_yu : (transition (-3) * odd) * (transition (-2) * odd) =
    embed reverseChart (1 - X ^ 4) := by
  calc
    _ = (transition (-3) * transition (-2)) * (odd * odd) := by ring
    _ = _ := by
      rw [transition_add, odd_sq]
      change QuadraticAlgebra.C (LaurentPolynomial.T (-5)) * QuadraticAlgebra.C h =
        QuadraticAlgebra.C (reverseChart (1-X^4))
      rw [← QuadraticAlgebra.C_mul]
      congr 1
      rw [h, mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      norm_num [reverseChart, LaurentPolynomial.T_zero]

private theorem left_m : embed Polynomial.toLaurentAlg (X ^ 4 - 1) =
    QuadraticAlgebra.C (LaurentPolynomial.T 4 - 1) := by
  simp [embed]

private theorem right_m : embed reverseChart (1 - X ^ 4) =
    QuadraticAlgebra.C (1 - LaurentPolynomial.T (-4)) := by
  simp [embed, reverseChart, LaurentPolynomial.T_pow]

private theorem stable_line (r : P →ₐ[ℂ] L) (n : ℤ) (p : Cₒ)
    (hp : p ∈ (chartLineMap r n).range) : deck p ∈ (chartLineMap r n).range := by
  obtain ⟨⟨a,b⟩,rfl⟩ := hp
  refine ⟨(a,-b), ?_⟩
  apply QuadraticAlgebra.ext <;> simp [chartLineMap, deck]

private def build_modification (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (n : ℤ)
    (m : P) (x y u : Cₒ) (hx : x = embed r X)
    (hy : y = transition n * odd)
    (hu : u = transition (n - (if n = 0 then 1 else -1)) * odd)
    (hxu : x*u = y) (hyu : y*u = embed r m) (hm : m.coeff 0 ≠ 0)
    (bez : ∃ a b : P, a * X + b * m = 1) :
    let S := (chartLineMap r n).range
    let T := (chartLineMap r (n - (if n = 0 then 1 else -1))).range
    PProd (S ≤ T ∧ lineChart S T x y (embed r m) u) (BranchQuotient S T x y) := by
  let k : ℤ := n - (if n = 0 then 1 else -1)
  obtain ⟨hi,hc,hs⟩ := local_data r n m x y u hx hy hu hxu hyu
  have Z (p q : P) : chartLineMap r k (p,q) = embed r p + embed r q * u := by
    rw [hu, chart_coordinates]
  have Y (p q : P) : chartLineMap r n (p,q) = embed r p + embed r q * y := by
    rw [hy, chart_coordinates]
  have incl (p q : P) : chartLineMap r n (p,q) = chartLineMap r k (p,X*q) := by
    rw [Y, Z, map_mul, ← hx, mul_comm x, mul_assoc, hxu]
  have timesX (p q : P) : x * chartLineMap r k (p,q) = chartLineMap r k (X*p,X*q) := by
    simp only [Z, map_mul, ← hx]
    ring
  have timesY (p q : P) : y * chartLineMap r k (p,q) = chartLineMap r k (m*q,X*p) := by
    simp only [Z, map_mul, ← hx]
    calc
      _ = y * embed r p + embed r q * (y*u) := by ring
      _ = embed r m * embed r q + embed r p * (x*u) := by rw [hyu,hxu]; ring
      _ = _ := by ring
  refine ⟨⟨hi,hc,hs,hxu,hyu,?_⟩, branch_data r hr n k m x y hm incl timesX timesY⟩
  obtain ⟨a,b,h⟩ := bez
  refine ⟨embed r a,embed r b,⟨(a,0),by simp [Y]⟩,⟨(b,0),by simp [Y]⟩,?_⟩
  rw [hx, ← map_mul, ← map_mul, ← map_add, h, map_one]

private theorem poly_left_inj : Function.Injective (Polynomial.toLaurentAlg (R := ℂ)) :=
  Polynomial.toLaurent_injective

private theorem poly_right_inj : Function.Injective reverseChart :=
  LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective

private def modF : Modification lineF true := by
  have hd := build_modification Polynomial.toLaurentAlg poly_left_inj 0 (X^4-1)
    (transition 1) odd (transition (-1) * odd) embed_left_X.symm
    (by rw [trans_zero, one_mul]) rfl left_xy left_yu (by simp)
    ⟨X^3,-1,by ring⟩
  exact ⟨⟨stable_line _ _, stable_line _ _⟩, hd.1.1, le_rfl, rfl,
    left_m ▸ hd.1.2, hd.2⟩

private def modG : Modification lineG false := by
  have hd := build_modification reverseChart poly_right_inj (-3) (1-X^4)
    (transition (-1)) (transition (-3) * odd) (transition (-2) * odd)
    embed_right_X.symm rfl rfl right_xy right_yu (by simp) ⟨X^3,1,by ring⟩
  exact ⟨⟨stable_line _ _, stable_line _ _⟩, le_rfl, hd.1.1, rfl,
    right_m ▸ hd.1.2, hd.2⟩

end

end OMA.HyperellipticEndomorphisms

-- Step H2 of mo-299682.R1: the two local modifications are the accepted proof's `modF` and `modG`.
open OMA.HyperellipticEndomorphisms
theorem OMA.solution : OMA.R_mo_299682_R1.H2 := ⟨⟨modF⟩, ⟨modG⟩⟩
