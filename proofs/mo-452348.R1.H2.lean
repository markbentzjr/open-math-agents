import OMAReductions.R_mo_452348_R1
import Mathlib
/- Crux. For every finite type ι, every additive commutative cancellative
monoid G, and all additive maps L R : ((ι → ℕ) × ℕ) →+ G, the additive
monoid of pairs (e,m) satisfying L (e,m) = R (e,m) is finitely generated.
Its coordinatewise minimal nonzero pairs generate it by repeated subtraction. -/

open scoped BigOperators

namespace OMA

private theorem fg_adjoin_shifted {K A ι : Type*} [CommRing K] [IsNoetherianRing K]
    [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
    (S : ι → Set A) (V : Subalgebra K A) (hV : V.FG)
    (hVS : V ≤ Algebra.adjoin K (⋃ i, S i))
    (shift : ∀ i, (S i).Nonempty → ∃ g : A, g ≠ 0 ∧ ∀ x ∈ S i, g * x ∈ V) :
    (Algebra.adjoin K (⋃ i, S i)).FG := by
  classical
  letI := isNoetherianRing_of_fg hV
  have small (i : ι) : ∃ T : Set A, T.Finite ∧ T ⊆ S i ∧
      S i ⊆ (V ⊔ Algebra.adjoin K T : Subalgebra K A) := by
    by_cases hne : (S i).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, Set.finite_empty, by simp [hne], by simp [hne]⟩
    obtain ⟨g, hg, hshift⟩ := shift i hne
    let E : Set V := {y | ∃ x ∈ S i, (y : A) = g * x}
    obtain ⟨t, ht, hspan⟩ :=
      (Submodule.fg_span_iff_fg_span_finset_subset E).mp
        (IsNoetherian.noetherian (Submodule.span V E))
    have pre (y : t) : ∃ x ∈ S i, ((y : V) : A) = g * x := ht y.property
    choose preimage hmem heq using pre
    let T := Set.range preimage
    let B := V ⊔ Algebra.adjoin K T
    have hVB : V ≤ B := le_sup_left
    have hadjoinB : Algebra.adjoin K T ≤ B := le_sup_right
    have hTB : T ⊆ B := fun _ hx => hadjoinB (Algebra.subset_adjoin hx)
    refine ⟨T, Set.finite_range _, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact hmem y
    have lift (y : V) (hy : y ∈ Submodule.span V (t : Set V)) :
        ∃ x ∈ B, (y : A) = g * x := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact ⟨preimage ⟨y, hy⟩, hTB (Set.mem_range_self _), heq ⟨y, hy⟩⟩
      | zero => exact ⟨0, zero_mem B, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨x, hx, hxy⟩ := hy
        obtain ⟨w, hw, hwz⟩ := hz
        exact ⟨x + w, add_mem hx hw, by
          change (y : A) + (z : A) = g * (x + w)
          rw [hxy, hwz, mul_add]⟩
      | smul r y _ hy =>
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨(r : A) * x, mul_mem (hVB r.property) hx, by
          change (r : A) * (y : A) = g * ((r : A) * x)
          rw [hxy, mul_left_comm]⟩
    intro x hx
    let y : V := ⟨g * x, hshift x hx⟩
    have hy : y ∈ Submodule.span V (t : Set V) :=
      hspan ▸ Submodule.subset_span (show y ∈ E from ⟨x, hx, rfl⟩)
    obtain ⟨w, hw, h⟩ := lift y hy
    have : x = w := mul_left_cancel₀ hg h
    exact this.symm ▸ hw
  choose T hTf hTS hST using small
  let U := ⋃ i, T i
  have hU : U ⊆ ⋃ i, S i := by
    rintro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hTS i hi⟩
  have heq : Algebra.adjoin K (⋃ i, S i) = V ⊔ Algebra.adjoin K U := by
    apply le_antisymm ?_ (sup_le hVS (Algebra.adjoin_mono hU))
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (sup_le_sup_left (Algebra.adjoin_mono (Set.subset_iUnion T i)) V) (hST i hi)
  rw [heq]
  exact hV.sup (Subalgebra.fg_def.mpr ⟨U, Set.finite_iUnion hTf, rfl⟩)

open AlgebraicGeometry CategoryTheory
open S_mo_452348

section Sections

variable {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
variable {M : Type} [AddCommMonoid M]

private theorem ord_unit_one (z : X) : X.ord (1 : X.functionField) z = 0 := by
  have h := X.ord_mul (x := z) (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
  simp only [mul_one] at h
  omega

private theorem ord_unit_mul (u v : X.functionFieldˣ) (z : X) :
    X.ord (↑(u * v) : X.functionField) z = X.ord (u : X.functionField) z +
      X.ord (v : X.functionField) z :=
  X.ord_mul u.ne_zero v.ne_zero

private def IsSection (E : M →+ WeilDivisor X) (m : M) (u : X.functionFieldˣ) : Prop :=
  ∀ z : PrimeDivisor X, 0 ≤ X.ord (u : X.functionField) z + E m z

private def sectionMonomials (E : M →+ WeilDivisor X) : Set (AddMonoidAlgebra X.functionField M) :=
  {p | ∃ m u, IsSection E m u ∧ p = AddMonoidAlgebra.single m (u : X.functionField)}

private def multipleMonomials (D : WeilDivisor X) (N : ℕ) :
    Set (AddMonoidAlgebra X.functionField ℕ) :=
  {p | ∃ m u, IsSection (sectionDegrees D) (N * m) u ∧
    p = AddMonoidAlgebra.single (N * m) (u : X.functionField)}

private theorem section_one (E : M →+ WeilDivisor X) : IsSection E 0 1 := by
  intro z
  simp [ord_unit_one]

private theorem section_mul (E : M →+ WeilDivisor X) {a b : M}
    {u v : X.functionFieldˣ} (hu : IsSection E a u) (hv : IsSection E b v) :
    IsSection E (a + b) (u * v) := by
  intro z
  rw [ord_unit_mul, map_add, Finsupp.add_apply]
  linarith [hu z, hv z]

private theorem section_pow (E : M →+ WeilDivisor X) {a : M}
    {u : X.functionFieldˣ} (hu : IsSection E a u) (m : ℕ) : IsSection E (m • a) (u ^ m) := by
  induction m with
  | zero => simpa using section_one E
  | succ m ih => simpa only [pow_succ, succ_nsmul] using section_mul E ih hu

private theorem sectionDegrees_apply_at (D : WeilDivisor X) (n : ℕ) (z : PrimeDivisor X) :
    sectionDegrees D n z = (n : ℤ) * D z := by
  change (n • D) z = _
  rw [Finsupp.smul_apply, nsmul_eq_mul]

private theorem recover_multiples (s : X ⟶ Spec (CommRingCat.of ℂ))
    (D : WeilDivisor X) (N : ℕ) (hN : 0 < N) :
    letI := functionFieldAlgebra s
    (Algebra.adjoin ℂ (multipleMonomials D N)).FG →
      (sectionAlgebra s (sectionDegrees D)).FG := by
  letI := functionFieldAlgebra s
  intro hV
  let E := sectionDegrees D
  let S (i : Fin N) : Set (AddMonoidAlgebra X.functionField ℕ) :=
    {p | ∃ d u, d % N = i.val ∧ IsSection E d u ∧
      p = AddMonoidAlgebra.single d (u : X.functionField)}
  have hUnion : (⋃ i, S i) = sectionMonomials E := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, d, u, _, hu, rfl⟩ := Set.mem_iUnion.mp hp
      exact ⟨d, u, hu, rfl⟩
    · rintro ⟨d, u, hu, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨d % N, Nat.mod_lt _ hN⟩, d, u, rfl, hu, rfl⟩
  change (Algebra.adjoin ℂ (sectionMonomials E)).FG
  rw [← hUnion]
  apply fg_adjoin_shifted S _ hV
  · apply Algebra.adjoin_mono
    rw [hUnion]
    rintro p ⟨m, u, hu, rfl⟩
    exact ⟨N * m, u, hu, rfl⟩
  · rintro i ⟨p, d, u, hd, hu, rfl⟩
    refine ⟨AddMonoidAlgebra.single ((N - 1) * d) (↑(u ^ (N - 1)) : X.functionField),
      by simpa using (u ^ (N - 1)).ne_zero, ?_⟩
    rintro q ⟨e, v, he, hv, rfl⟩
    rw [AddMonoidAlgebra.single_mul_single]
    have hdiv : N ∣ (N - 1) * d + e := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, he, ← hd, ← Nat.add_mod, mul_comm (N - 1) d, ← Nat.mul_succ,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mul_mod_left]
    obtain ⟨m, hm⟩ := hdiv
    apply Algebra.subset_adjoin
    have hsec : IsSection E ((N - 1) * d + e) (u ^ (N - 1) * v) :=
      section_mul E (by simpa [nsmul_eq_mul] using section_pow E hu (N - 1)) hv
    exact ⟨m, u ^ (N - 1) * v, hm ▸ hsec, by rw [← hm, Units.val_mul]⟩

end Sections

end OMA

/-- Step H2: finite generation of the section algebra of `n • D` (`n > 0`) descends to `D`.
The `recover_multiples` lemma of the accepted proof needs finite generation of the subalgebra
generated by the monomials in degrees divisible by `n`; this is the image of the section algebra of
`n • D` under the degree-doubling map `m ↦ n * m`. -/
theorem OMA.solution : OMA.R_mo_452348_R1.H2 := by
  intro X _ _ s D n hn hfin
  letI := OMA.S_mo_452348.functionFieldAlgebra s
  apply (Subalgebra.fg_iff_finiteType _).mp
  apply OMA.recover_multiples s D n hn
  have hfg : (OMA.S_mo_452348.sectionAlgebra s (OMA.S_mo_452348.sectionDegrees (n • D))).FG :=
    (Subalgebra.fg_iff_finiteType _).mpr hfin
  let φ : AddMonoidAlgebra X.functionField ℕ →ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ :=
    AddMonoidAlgebra.mapDomainAlgHom ℂ X.functionField (AddMonoidHom.mulLeft n)
  have hmap : ∀ (m : ℕ) (f : X.functionField),
      φ (AddMonoidAlgebra.single m f) = AddMonoidAlgebra.single (n * m) f := by
    intro m f
    first
    | simp [φ]
    | (rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl)
  have key : ∀ (m : ℕ) (z : OMA.S_mo_452348.PrimeDivisor X),
      OMA.S_mo_452348.sectionDegrees D (n * m) z =
        OMA.S_mo_452348.sectionDegrees (n • D) m z := by
    intro m z
    first
    | (rw [OMA.sectionDegrees_apply_at, OMA.sectionDegrees_apply_at, Finsupp.smul_apply, nsmul_eq_mul]; push_cast; ring)
    | (simp only [OMA.sectionDegrees_apply_at, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul]; ring)
  have heq : (OMA.S_mo_452348.sectionAlgebra s
      (OMA.S_mo_452348.sectionDegrees (n • D))).map φ =
      Algebra.adjoin ℂ (OMA.multipleMonomials D n) := by
    unfold OMA.S_mo_452348.sectionAlgebra
    rw [AlgHom.map_adjoin]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨m, f, hf, rfl⟩, rfl⟩
      refine ⟨m, f, ?_, hmap m _⟩
      intro z
      have h1 := hf z
      have h2 := key m z
      linarith
    · rintro ⟨m, f, hf, rfl⟩
      refine ⟨AddMonoidAlgebra.single m (f : X.functionField), ⟨m, f, ?_, rfl⟩, hmap m _⟩
      intro z
      have h1 := hf z
      have h2 := key m z
      linarith
  have h3 := hfg.map φ
  rw [heq] at h3
  exact h3
