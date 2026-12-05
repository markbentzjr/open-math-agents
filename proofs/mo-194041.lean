import OMAStatements.S_mo_194041
import Mathlib

namespace OMA.P_mo_194041

open OMA.S_mo_194041

private noncomputable def delta : RatXY :=
  algebraMap PolyXY RatXY (MvPolynomial.X 0 - MvPolynomial.X 1)

private theorem delta_ne : delta ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap PolyXY RatXY) := IsFractionRing.injective _ _
  have heq : (MvPolynomial.X 0 : PolyXY) - MvPolynomial.X 1 = 0 :=
    hinj (by simpa [delta] using h)
  exact (by decide : (0 : Fin 2) ≠ 1) (MvPolynomial.X_injective (sub_eq_zero.mp heq))

private theorem swap_delta : swapXY delta = -delta := by
  simp [swapXY, delta, MvPolynomial.renameEquiv, MvPolynomial.rename_X, neg_sub]

private theorem swap_involutive (z : RatXY) : swapXY (swapXY z) = z := by
  have h : swapXY.symm = swapXY := by simp [swapXY, MvPolynomial.renameEquiv_symm]
  rw [← h]
  exact swapXY.symm_apply_apply z

theorem main : ∃ (I : Type) (b : Module.Basis I ℚ RatXY) (π : Equiv.Perm I),
    ∀ i, swapXY (b i) = b (π i) := by
  let P : Submodule ℚ RatXY := (swapXY.toLinearMap - LinearMap.id).ker
  have memP (z : RatXY) : z ∈ P ↔ swapXY z = z := by
    simp [P, LinearMap.mem_ker, sub_eq_zero]
  let S : P × P →ₗ[ℚ] RatXY :=
    { toFun := fun w => (w.1 : RatXY) + w.2 + delta * ((w.1 : RatXY) - w.2)
      map_add' := by
        intro p q
        change ((p.1 : RatXY) + q.1) + ((p.2 : RatXY) + q.2) +
          delta * (((p.1 : RatXY) + q.1) - ((p.2 : RatXY) + q.2)) =
          ((p.1 : RatXY) + p.2 + delta * ((p.1 : RatXY) - p.2)) +
          ((q.1 : RatXY) + q.2 + delta * ((q.1 : RatXY) - q.2))
        ring
      map_smul' := by
        intro c w
        change (c • (w.1 : RatXY)) + (c • (w.2 : RatXY)) +
          delta * ((c • (w.1 : RatXY)) - (c • (w.2 : RatXY))) =
          c • ((w.1 : RatXY) + w.2 + delta * ((w.1 : RatXY) - w.2))
        simp only [Algebra.smul_def]
        ring }
  have hS (p q : P) : swapXY (S (p, q)) = S (q, p) := by
    change swapXY ((p : RatXY) + q + delta * ((p : RatXY) - q)) =
      (q : RatXY) + p + delta * ((q : RatXY) - p)
    rw [map_add, map_add, map_mul, map_sub, swap_delta,
      (memP p).mp p.property, (memP q).mp q.property]
    ring
  have hinj : Function.Injective S := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ e
    have es := congrArg swapXY e
    rw [hS, hS] at es
    change (p : RatXY) + q + delta * ((p : RatXY) - q) =
      (p' : RatXY) + q' + delta * ((p' : RatXY) - q') at e
    change (q : RatXY) + p + delta * ((q : RatXY) - p) =
      (q' : RatXY) + p' + delta * ((q' : RatXY) - p') at es
    have hpq : (p : RatXY) + q = (p' : RatXY) + q' := by
      linear_combination (e + es) / 2
    have hd : delta * ((p : RatXY) - q - ((p' : RatXY) - q')) = 0 := by
      linear_combination (e - es) / 2
    have hd' : (p : RatXY) - q = (p' : RatXY) - q' :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left delta_ne)
    exact Prod.ext (Subtype.ext (by linear_combination (hpq + hd') / 2))
      (Subtype.ext (by linear_combination (hpq - hd') / 2))
  have hsurj : Function.Surjective S := by
    intro z
    let s : RatXY := (z + swapXY z) / 2
    let t : RatXY := (z - swapXY z) / (2 * delta)
    have hs : s ∈ P := (memP _).mpr (by simp [s, swap_involutive, add_comm, map_ofNat])
    have ht : t ∈ P := (memP _).mpr (by
      simp only [t, map_div₀, map_sub, map_mul, map_ofNat, swap_involutive, swap_delta]
      field_simp [delta_ne] <;> ring)
    have hp : (s + t) / 2 ∈ P := (memP _).mpr (by simp [(memP _).mp hs, (memP _).mp ht, map_ofNat])
    have hq : (s - t) / 2 ∈ P := (memP _).mpr (by simp [(memP _).mp hs, (memP _).mp ht, map_ofNat])
    refine ⟨(⟨_, hp⟩, ⟨_, hq⟩), ?_⟩
    change (s + t) / 2 + (s - t) / 2 + delta * ((s + t) / 2 - (s - t) / 2) = z
    dsimp [s, t]
    field_simp [delta_ne] <;> ring
  let e := LinearEquiv.ofBijective S ⟨hinj, hsurj⟩
  let b := Module.Basis.ofVectorSpace ℚ P
  refine ⟨_, (b.prod b).map e, Equiv.sumComm _ _, ?_⟩
  rintro (i | i)
  · change swapXY (S ((b.prod b) (Sum.inl i))) = S ((b.prod b) (Sum.inr i))
    rw [Module.Basis.prod_apply, Module.Basis.prod_apply]
    exact hS (b i) 0
  · change swapXY (S ((b.prod b) (Sum.inr i))) = S ((b.prod b) (Sum.inl i))
    rw [Module.Basis.prod_apply, Module.Basis.prod_apply]
    exact hS 0 (b i)

end OMA.P_mo_194041

theorem OMA.solution : type_of% @OMA.S_mo_194041.main := OMA.P_mo_194041.main
