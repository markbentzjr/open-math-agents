import OMAStatements.S_mo_394762
import Mathlib

/-!
# MO 394762: Jacobson density, Riesz representatives and rank-one interpolants

* The first conjunct is Mathlib's `jacobson_density` (a simple module is semisimple).
* Riesz: `r = (toDual 𝕜 H).symm φ`, unique by `ext_inner_right`.
* If `A` contains every `rankOne 𝕜 y u : z ↦ ⟪u, z⟫ y`, then for `x ≠ 0` the element
  `⟪x, x⟫⁻¹ • rankOne 𝕜 y x ∈ A` sends `x` to `y`. So `H` is a simple `A`-module, and an
  `A`-linear `f` satisfies `f y = ⟪u, u⟫⁻¹ ⟪u, f u⟫ • y` for any fixed `u ≠ 0`.
* For linearly independent `x`, the span `V` has the basis `x`. The dual vectors `u i ∈ V` are the
  Riesz representatives, in `V`, of the coordinate functionals. Then `⟪u i, x j⟫ = δ_ij`, and
  `T = ∑ rankOne (y i) (u i)` lies in `A` and sends `x j` to `y j`.
-/

namespace OMA.P394762

open InnerProductSpace

theorem main' :
    (∀ (R U : Type*) [Ring R] [AddCommGroup U] [Module R U] [IsSimpleModule R U]
      (φ : Module.End (Module.End R U) U) (X : Finset U),
      ∃ r : R, ∀ x ∈ X, φ x = r • x) ∧
    ∀ (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [CompleteSpace H],
      (∀ φ : H →L[𝕜] 𝕜, ∃! r : H, ∀ x : H, φ x = inner 𝕜 r x) ∧
      ∀ (A : Subalgebra 𝕜 (H →L[𝕜] H)),
        (∀ y u : H, rankOne 𝕜 y u ∈ A) →
        (Nontrivial H → IsSimpleModule A H ∧
          ∀ f : Module.End A H, ∃ c : 𝕜, ∀ x : H, f x = c • x) ∧
        ∀ (n : ℕ) (x : Fin n → H), LinearIndependent 𝕜 x →
          ∃ u : Fin n → Submodule.span 𝕜 (Set.range x),
            (∀ i j, inner 𝕜 (u i : H) (x j) = if i = j then 1 else 0) ∧
            ∀ y : Fin n → H,
              let T : H →L[𝕜] H := ∑ i, rankOne 𝕜 (y i) (u i : H)
              T ∈ A ∧ ∀ j, T (x j) = y j := by
  refine ⟨fun R U _ _ _ _ φ X => jacobson_density φ X, ?_⟩
  intro 𝕜 H _ _ _ _
  refine ⟨?_, ?_⟩
  · -- Riesz representation
    intro φ
    refine ⟨(toDual 𝕜 H).symm φ, fun x => (toDual_symm_apply).symm, ?_⟩
    intro r hr
    apply ext_inner_right 𝕜
    intro v
    rw [← hr v, toDual_symm_apply]
  intro A hA
  -- the interpolating element of `A` sending `x ≠ 0` to `y`
  have key : ∀ x : H, x ≠ 0 → ∀ y : H,
      ∃ a : A, a • x = y ∧ (a : H →L[𝕜] H) = (inner 𝕜 x x)⁻¹ • rankOne 𝕜 y x := by
    intro x hx y
    refine ⟨⟨(inner 𝕜 x x)⁻¹ • rankOne 𝕜 y x, A.smul_mem (hA y x) _⟩, ?_, rfl⟩
    have hxx : inner 𝕜 x x ≠ (0 : 𝕜) := inner_self_ne_zero.mpr hx
    change ((inner 𝕜 x x)⁻¹ • rankOne 𝕜 y x) x = y
    rw [FunLike.coe_smul, Pi.smul_apply, rankOne_apply, smul_smul, inv_mul_cancel₀ hxx,
      one_smul]
  refine ⟨fun hH => ⟨?_, ?_⟩, ?_⟩
  · -- simplicity
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨hH, fun x hx y => ?_⟩
    obtain ⟨a, ha, -⟩ := key x hx y
    exact ⟨a, by simpa using ha⟩
  · -- Schur: module endomorphisms are scalars
    intro f
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    refine ⟨(inner 𝕜 u u)⁻¹ * inner 𝕜 u (f u), fun x => ?_⟩
    obtain ⟨a, ha, ha'⟩ := key u hu x
    have h1 : f x = a • f u := by rw [← ha, map_smul]
    rw [h1, Subalgebra.smul_def, ha', ContinuousLinearMap.smul_def,
      FunLike.coe_smul, Pi.smul_apply, rankOne_apply, smul_smul]
  · -- dual vectors and interpolation
    intro n x hx
    let V := Submodule.span 𝕜 (Set.range x)
    let b : Module.Basis (Fin n) 𝕜 V := Module.Basis.span hx
    have : FiniteDimensional 𝕜 V := Module.Finite.of_basis b
    have : CompleteSpace V := V.complete_of_finiteDimensional.completeSpace_coe
    let φ : Fin n → StrongDual 𝕜 V := fun i => LinearMap.toContinuousLinearMap (b.coord i)
    let u : Fin n → V := fun i => (toDual 𝕜 V).symm (φ i)
    have hu : ∀ i j, inner 𝕜 (u i : H) (x j) = if i = j then 1 else 0 := by
      intro i j
      have hb : ((b j : V) : H) = x j := by rw [Module.Basis.span_apply]
      rw [← hb, ← Submodule.coe_inner, toDual_symm_apply]
      simp only [φ, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    refine ⟨u, hu, fun y => ?_⟩
    intro T
    refine ⟨Subalgebra.sum_mem _ fun i _ => hA _ _, fun j => ?_⟩
    simp only [T, FunLike.coe_sum, Finset.sum_apply, rankOne_apply, hu, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end OMA.P394762

theorem OMA.solution : type_of% @OMA.S_mo_394762.main := OMA.P394762.main'
