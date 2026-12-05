import OMAStatements.S_mo_226175

namespace OMA.P_mo_226175

open Polynomial

/-- The irreducible quadratic `X^2 + X + 1` over `ZMod 2`. -/
private noncomputable def qPoly : Polynomial (ZMod 2) := X ^ 2 + X + 1

private lemma qPoly_natDegree : qPoly.natDegree = 2 := by
  unfold qPoly
  compute_degree!

private lemma qPoly_not_isUnit : ¬ IsUnit qPoly := by
  intro hu
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have h2 := qPoly_natDegree
  omega

/-- The field extension `𝔽₄ = 𝔽₂[α]/(α² + α + 1)`. -/
private abbrev F4 : Type := AdjoinRoot qPoly

private lemma F4_one_ne_zero : (1 : F4) ≠ 0 := by
  intro h
  have h1 : (1 : Polynomial (ZMod 2)) ∈ Ideal.span ({qPoly} : Set (Polynomial (ZMod 2))) := by
    have := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact this
  rw [Ideal.mem_span_singleton] at h1
  exact qPoly_not_isUnit (isUnit_of_dvd_one h1)

private lemma F4_root_sq_sub :
    (AdjoinRoot.root qPoly) ^ 2 - AdjoinRoot.root qPoly = 1 := by
  have h2 : (2 : F4) = 0 := by
    have hZ : (AdjoinRoot.of qPoly) (1 + 1) = 0 := by
      rw [show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
    rw [map_add, map_one] at hZ
    linear_combination hZ
  have hsum : (AdjoinRoot.root qPoly) ^ 2 + AdjoinRoot.root qPoly + 1 = 0 := by
    have hr := AdjoinRoot.eval₂_root qPoly
    change eval₂ (AdjoinRoot.of qPoly) (AdjoinRoot.root qPoly) (X ^ 2 + X + 1) = 0 at hr
    simpa [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using hr
  have hadd : (AdjoinRoot.root qPoly) ^ 2 - AdjoinRoot.root qPoly - 1 =
      ((AdjoinRoot.root qPoly) ^ 2 + AdjoinRoot.root qPoly + 1) -
      2 * (AdjoinRoot.root qPoly + 1) := by ring
  rw [hsum, h2] at hadd
  simp only [zero_mul, sub_zero] at hadd
  exact sub_eq_zero.mp hadd

/-- In `ZMod 2`, `n^2 - n = 0` for every integer `n`. -/
private lemma zmod2_sq_sub (n : ℤ) : ((n : ZMod 2)) ^ 2 - (n : ZMod 2) = 0 := by
  have h : ∀ x : ZMod 2, x ^ 2 - x = 0 := by decide
  exact h (n : ZMod 2)

/-- An integral domain has at most two idempotents (`0` and `1`), hence finitely many. -/
private lemma finite_idempotents_of_isDomain {D : Type*} [CommRing D] [IsDomain D] :
    {e : D | IsIdempotentElem e}.Finite := by
  have hsub : {e : D | IsIdempotentElem e} ⊆ ({0, 1} : Set D) := by
    intro e he
    have hmul : e * (e - 1) = 0 := by
      have : e * e = e := he
      linear_combination this
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  exact (Set.finite_singleton (1 : D)).insert 0 |>.subset hsub

end OMA.P_mo_226175

open OMA.P_mo_226175 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226175.main) := by
  intro H
  let R := MvPolynomial ℕ (ZMod 2)
  let f : ℕ → Polynomial R := fun k => C (MvPolynomial.X k) * (X ^ 2 - X)
  -- Step 1: For every A ⊆ ℤ, every generator f_i(n)^2 - f_i(n) vanishes in R.
  have hA_fin : ∀ (A : Set ℤ),
      {e : R ⧸ Ideal.span {r : R | ∃ (i : ℕ) (n : ℤ), n ∈ A ∧
          r = ((f i).eval (n : R)) ^ 2 - (f i).eval (n : R)} |
        IsIdempotentElem e}.Finite := by
    intro A
    set J : Ideal R := Ideal.span {r : R | ∃ (i : ℕ) (n : ℤ), n ∈ A ∧
        r = ((f i).eval (n : R)) ^ 2 - (f i).eval (n : R)}
    have hJ_bot : J = ⊥ := by
      rw [eq_bot_iff, Ideal.span_le]
      rintro r ⟨i, n, _, rfl⟩
      have hcast : ((n : R) ^ 2 - (n : R)) = 0 := by
        have h1 : (n : R) = MvPolynomial.C (n : ZMod 2) := by
          simp
        rw [h1, ← map_pow, ← map_sub, zmod2_sq_sub n, map_zero]
      have heval : (f i).eval (n : R) = 0 := by
        simp [f, hcast]
      simp [heval]
    -- R ⧸ ⊥ is isomorphic to the integral domain R = MvPolynomial ℕ (ZMod 2)
    have hdom : IsDomain (R ⧸ J) := by
      rw [hJ_bot]
      exact (RingEquiv.quotientBot R).toMulEquiv.isDomain R
    exact finite_idempotents_of_isDomain
  -- Step 2: Apply hypothesis H to get finiteness of idempotents in Q = R[x] / Jx
  have hQ_fin := H R ℕ f hA_fin
  set Jx : Ideal (Polynomial R) :=
    Ideal.span {p : Polynomial R | ∃ i : ℕ, p = (f i) ^ 2 - f i}
  let mk : Polynomial R →+* (Polynomial R ⧸ Jx) := Ideal.Quotient.mk Jx
  -- Step 3: Each mk (f k) is idempotent in Q
  have hidem : ∀ k : ℕ, IsIdempotentElem (mk (f k)) := by
    intro k
    have hmem : (f k) ^ 2 - f k ∈ Jx := Ideal.subset_span ⟨k, rfl⟩
    have h0 : mk ((f k) ^ 2 - f k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow, sq] at h0
    exact sub_eq_zero.mp h0
  -- Step 4: The map k ↦ mk (f k) is injective, tested via evaluation into F4
  have hinj : Function.Injective (fun k : ℕ => mk (f k)) := by
    intro j k hjk
    -- Construct φ_j : Polynomial R →+* F4 sending X ↦ α, t_j ↦ 1, t_m ↦ 0 (m ≠ j)
    let ψ : R →+* F4 :=
      MvPolynomial.eval₂Hom (AdjoinRoot.of qPoly) (fun m => if m = j then 1 else 0)
    let φ : Polynomial R →+* F4 := Polynomial.eval₂RingHom ψ (AdjoinRoot.root qPoly)
    have hφ_f : ∀ m : ℕ, φ (f m) = if m = j then 1 else 0 := by
      intro m
      simp only [f, φ, ψ, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_sub, eval₂_pow, eval₂_X,
        F4_root_sq_sub, mul_one]
      exact MvPolynomial.eval₂Hom_X' _ _ m
    have hker : Jx ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      rintro p ⟨m, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, hφ_f m]
      split_ifs <;> simp
    let φbar : (Polynomial R ⧸ Jx) →+* F4 := Ideal.Quotient.lift Jx φ hker
    have heval_eq : φbar (mk (f j)) = φbar (mk (f k)) := congr_arg φbar hjk
    have h1 : φ (f j) = φ (f k) := heval_eq
    rw [hφ_f j, hφ_f k, if_pos rfl] at h1
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h1
    exact F4_one_ne_zero h1
  -- Step 5: Contradiction with finiteness of idempotents in Q
  have hsub : Set.range (fun k : ℕ => mk (f k)) ⊆
      {e : Polynomial R ⧸ Jx | IsIdempotentElem e} := by
    rintro _ ⟨k, rfl⟩
    exact hidem k
  exact Set.infinite_range_of_injective hinj (hQ_fin.subset hsub)
