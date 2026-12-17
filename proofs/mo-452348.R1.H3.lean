import OMAReductions.R_mo_452348_R1
import Mathlib
/- Crux. For every finite type ι, every additive commutative cancellative
monoid G, and all additive maps L R : ((ι → ℕ) × ℕ) →+ G, the additive
monoid of pairs (e,m) satisfying L (e,m) = R (e,m) is finitely generated.
Its coordinatewise minimal nonzero pairs generate it by repeated subtraction. -/

open scoped BigOperators

namespace OMA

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

private theorem ord_unit_pow (u : X.functionFieldˣ) (m : ℕ) (z : X) :
    X.ord (↑(u ^ m) : X.functionField) z = (m : ℤ) * X.ord (u : X.functionField) z := by
  induction m with
  | zero => simp [ord_unit_one]
  | succ m hm =>
    rw [pow_succ, ord_unit_mul, hm, Nat.cast_succ, add_mul, one_mul]

private theorem sectionDegrees_apply_at (D : WeilDivisor X) (n : ℕ) (z : PrimeDivisor X) :
    sectionDegrees D n z = (n : ℤ) * D z := by
  change (n • D) z = _
  rw [Finsupp.smul_apply, nsmul_eq_mul]

end Sections

end OMA

/-- Step H3: changing a divisor by a principal divisor `div u` preserves the graded section algebra.
The twist `single m c ↦ single m (c * u ^ m)` is a `ℂ`-algebra automorphism of the monoid algebra
`K[ℕ]`; it maps the generators of the `A`-section algebra bijectively onto those of the `B`-section
algebra because `ord (f * u ^ m) + m * B = ord f + m * A`. -/
theorem OMA.solution : OMA.R_mo_452348_R1.H3 := by
  intro X _ _ s A B u hAB
  letI := OMA.S_mo_452348.functionFieldAlgebra s
  obtain ⟨tw, htw⟩ : ∃ tw : X.functionFieldˣ →
      (AddMonoidAlgebra X.functionField ℕ →ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ),
      ∀ (v : X.functionFieldˣ) (m : ℕ) (c : X.functionField),
        tw v (AddMonoidAlgebra.single m c) =
          AddMonoidAlgebra.single m (c * ((v ^ m : X.functionFieldˣ) : X.functionField)) := by
    refine ⟨fun v => AddMonoidAlgebra.liftNCAlgHom
      (AddMonoidAlgebra.singleZeroAlgHom (R := ℂ) (A := X.functionField) (M := ℕ))
      (powersHom (AddMonoidAlgebra X.functionField ℕ)
        (AddMonoidAlgebra.single 1 (v : X.functionField)))
      (fun _ _ => Commute.all _ _), ?_⟩
    intro v m c
    first
    | simp [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    | (simp only [AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
        AddMonoidAlgebra.singleZeroAlgHom_apply, powersHom_apply, Multiplicative.toAdd_ofAdd,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul,
        mul_one, Units.val_pow_eq_pow_val]; rfl)
  have hcancel : ∀ (v : X.functionFieldˣ) (m : ℕ),
      ((v ^ m : X.functionFieldˣ) : X.functionField) *
        ((v⁻¹ ^ m : X.functionFieldˣ) : X.functionField) = 1 := by
    intro v m
    have h : v ^ m * v⁻¹ ^ m = 1 := by
      rw [← mul_pow]
      simp
    rw [← Units.val_mul, h, Units.val_one]
  have hinv : ∀ z : X, X.ord ((u⁻¹ : X.functionFieldˣ) : X.functionField) z =
      - X.ord (u : X.functionField) z := by
    intro z
    have h := OMA.ord_unit_mul u u⁻¹ z
    have h1 : u * u⁻¹ = 1 := by simp
    rw [h1, Units.val_one, OMA.ord_unit_one] at h
    linarith
  have hdeg : ∀ (m : ℕ) (z : OMA.S_mo_452348.PrimeDivisor X),
      OMA.S_mo_452348.sectionDegrees A m z = OMA.S_mo_452348.sectionDegrees B m z +
        (m : ℤ) * X.ord (u : X.functionField) z := by
    intro m z
    rw [OMA.sectionDegrees_apply_at, OMA.sectionDegrees_apply_at, hAB z]
    ring
  have hinj : ∀ (v : X.functionFieldˣ) (x : AddMonoidAlgebra X.functionField ℕ),
      tw v⁻¹ (tw v x) = x := by
    intro v x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | single m c =>
      rw [htw, htw, mul_assoc, hcancel, mul_one]
  let Φe : AddMonoidAlgebra X.functionField ℕ ≃ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ :=
    AlgEquiv.ofAlgHom (tw u) (tw u⁻¹)
      (AlgHom.ext fun x => by
        have h := hinj u⁻¹ x
        rw [inv_inv] at h
        exact h)
      (AlgHom.ext fun x => hinj u x)
  have hΦ : ∀ (m : ℕ) (c : X.functionField),
      (Φe : AddMonoidAlgebra X.functionField ℕ →ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ)
          (AddMonoidAlgebra.single m c) =
        AddMonoidAlgebra.single m (c * ((u ^ m : X.functionFieldˣ) : X.functionField)) := by
    intro m c
    exact htw u m c
  have hmapeq : (OMA.S_mo_452348.sectionAlgebra s (OMA.S_mo_452348.sectionDegrees A)).map
        (Φe : AddMonoidAlgebra X.functionField ℕ →ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ) =
      OMA.S_mo_452348.sectionAlgebra s (OMA.S_mo_452348.sectionDegrees B) := by
    unfold OMA.S_mo_452348.sectionAlgebra
    rw [AlgHom.map_adjoin]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨m, f, hf, rfl⟩, rfl⟩
      refine ⟨m, f * u ^ m, ?_, ?_⟩
      · intro z
        have h1 := hf z
        have h2 := hdeg m z
        have h3 : X.ord ((↑(f * u ^ m) : X.functionField)) z =
            X.ord (f : X.functionField) z + (m : ℤ) * X.ord (u : X.functionField) z := by
          rw [OMA.ord_unit_mul, OMA.ord_unit_pow]
        linarith
      · rw [hΦ, Units.val_mul]
    · rintro ⟨m, g, hg, rfl⟩
      refine ⟨AddMonoidAlgebra.single m ((g * u⁻¹ ^ m : X.functionFieldˣ) : X.functionField),
        ⟨m, g * u⁻¹ ^ m, ?_, rfl⟩, ?_⟩
      · intro z
        have h1 := hg z
        have h2 := hdeg m z
        have h3 : X.ord ((↑(g * u⁻¹ ^ m) : X.functionField)) z =
            X.ord (g : X.functionField) z - (m : ℤ) * X.ord (u : X.functionField) z := by
          rw [OMA.ord_unit_mul, OMA.ord_unit_pow, hinv]
          ring
        linarith
      · rw [hΦ, ← Units.val_mul, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
  exact ⟨(AlgEquiv.subalgebraMap Φe
    (OMA.S_mo_452348.sectionAlgebra s (OMA.S_mo_452348.sectionDegrees A))).trans
    (Subalgebra.equivOfEq _ _ hmapeq)⟩
