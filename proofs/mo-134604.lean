import OMAStatements.S_mo_134604
import Mathlib

namespace OMA.P_mo_134604

open scoped TensorProduct

private lemma embeddingAlgHom_tmul (L : Type) [Field L] [Algebra ℚ L]
    (z : ℂ) (a : L) (σ : L →+* ℂ) :
    OMA.S_mo_134604.embeddingAlgHom L (z ⊗ₜ[ℚ] a) σ = z * σ a := by
  simp [OMA.S_mo_134604.embeddingAlgHom]

private lemma embeddingAlgHom_bijective (L : Type) [Field L] [Algebra ℚ L] [Module.Finite ℚ L] :
    Function.Bijective (OMA.S_mo_134604.embeddingAlgHom L) := by
  classical
  let eHom : (L →+* ℂ) ≃ (L →ₐ[ℚ] ℂ) :=
    { toFun := RingHom.toRatAlgHom
      invFun := AlgHom.toRingHom
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  have : Fintype (L →ₐ[ℚ] ℂ) := Fintype.ofFinite (L →ₐ[ℚ] ℂ)
  have : Fintype (L →+* ℂ) := Fintype.ofEquiv (L →ₐ[ℚ] ℂ) eHom.symm
  have hcard : Fintype.card (L →+* ℂ) = Module.finrank ℚ L := by
    rw [Fintype.card_congr eHom]
    convert AlgHom.card ℚ L ℂ
  have hdim : Module.finrank ℂ (ℂ ⊗[ℚ] L) = Module.finrank ℂ ((L →+* ℂ) → ℂ) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, Module.finrank_pi_fintype]
    simp [hcard]
  let Φ : (ℂ ⊗[ℚ] L) →ₗ[ℂ] ((L →+* ℂ) → ℂ) := (OMA.S_mo_134604.embeddingAlgHom L).toLinearMap
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : LinearMap.range Φ < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range Φ) hlt
    let c : (L →ₐ[ℚ] ℂ) → ℂ := fun σ => f (Pi.single σ.toRingHom 1)
    have hlin : LinearIndependent ℂ (fun σ : L →ₐ[ℚ] ℂ => σ.toLinearMap) :=
      linearIndependent_algHom_toLinearMap ℚ L ℂ
    have hsum0 : ∑ σ : L →ₐ[ℚ] ℂ, c σ • σ.toLinearMap = 0 := by
      ext a
      simp only [LinearMap.sum_apply, LinearMap.smul_apply,
        AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply]
      have hdecomp : (∑ τ : L →+* ℂ, (τ a) • Pi.single τ (1 : ℂ)) = Φ (1 ⊗ₜ[ℚ] a) := by
        ext τ'
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change τ' a = OMA.S_mo_134604.embeddingAlgHom L (1 ⊗ₜ[ℚ] a) τ'
        rw [embeddingAlgHom_tmul, one_mul]
      have hf0 : f (Φ (1 ⊗ₜ[ℚ] a)) = 0 := hf_ker (LinearMap.mem_range_self Φ (1 ⊗ₜ[ℚ] a))
      rw [← hdecomp, map_sum] at hf0
      have hrew : (∑ σ : L →ₐ[ℚ] ℂ, c σ * σ a) =
          ∑ τ : L →+* ℂ, f ((τ a) • Pi.single τ (1 : ℂ)) := by
        refine (Fintype.sum_equiv eHom (fun τ => f ((τ a) • Pi.single τ (1 : ℂ)))
          (fun σ => c σ * σ a) ?_).symm
        intro τ
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      rw [hrew, hf0]
    have hc0 : ∀ σ : L →ₐ[ℚ] ℂ, c σ = 0 := Fintype.linearIndependent_iff.mp hlin c hsum0
    apply hf_ne
    apply LinearMap.ext
    intro g
    have hg : g = ∑ τ : L →+* ℂ, (g τ) • Pi.single τ (1 : ℂ) := by
      ext τ'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hg, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [map_smul, smul_eq_mul]
    have hτ : f (Pi.single τ 1) = 0 := by
      simpa [c, eHom] using hc0 (eHom τ)
    rw [hτ, mul_zero]
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

private noncomputable def tensorPiEquiv (L : Type) [Field L] [Algebra ℚ L] (r : ℕ) :
    (ℂ ⊗[ℚ] (Fin r → L)) ≃ₗ[ℂ] (Fin r → (ℂ ⊗[ℚ] L)) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i => LinearMap.baseChange ℂ (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r => L) i))
    (∑ i : Fin r, (LinearMap.baseChange ℂ (LinearMap.single ℚ (fun _ : Fin r => L) i)).comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ ⊗[ℚ] L) i))
    (by
      apply LinearMap.ext
      intro g
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply,
        LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
      have hterm : ∀ i : Fin r,
          LinearMap.baseChange ℂ (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r => L) j)
            (LinearMap.baseChange ℂ (LinearMap.single ℚ (fun _ : Fin r => L) i) (g i)) =
          if i = j then g i else 0 := by
        intro i
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
        by_cases hij : i = j
        · subst hij
          have hcomp : (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r => L) i).comp
              (LinearMap.single ℚ (fun _ : Fin r => L) i) = LinearMap.id := by
            ext x
            simp
          rw [hcomp, LinearMap.baseChange_id, LinearMap.id_apply, if_pos rfl]
        · have hcomp : (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r => L) j).comp
              (LinearMap.single ℚ (fun _ : Fin r => L) i) = 0 := by
            ext x
            simp [hij]
          have hzero : LinearMap.baseChange ℂ (0 : L →ₗ[ℚ] L) = 0 := by
            apply LinearMap.ext
            intro w
            refine TensorProduct.induction_on w (by simp) (fun z x => by simp)
              (fun _ _ _ _ => by simp)
          rw [hcomp, hzero, LinearMap.zero_apply, if_neg hij]
      simp [hterm])
    (by
      apply LinearMap.ext
      intro w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro z f
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
          LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.baseChange_tmul]
        rw [← TensorProduct.tmul_sum]
        congr 1
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      · intro x y ihx ihy
        simp only [map_add, ihx, ihy])

private def swapPiEquiv (L : Type) [Field L] (r : ℕ) :
    (Fin r → (L →+* ℂ) → ℂ) ≃ₗ[ℂ] ((L →+* ℂ) → (Fin r → ℂ)) where
  toFun f σ i := f i σ
  invFun g i σ := g σ i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma main_proof :
    ∀ (L V : Type) [Field L] [Algebra ℚ L] [Module.Finite ℚ L]
      [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
      [Module L V] [IsScalarTower ℚ L V] [DecidableEq (L →+* ℂ)],
      Function.Bijective (OMA.S_mo_134604.embeddingAlgHom L) ∧
      DirectSum.IsInternal (OMA.S_mo_134604.eigenspace L V) ∧
      ∀ σ : L →+* ℂ, Module.finrank ℂ (OMA.S_mo_134604.eigenspace L V σ) = Module.finrank L V := by
  intro L V _ _ _ _ _ _ _ _ _
  have hΦ_bij : Function.Bijective (OMA.S_mo_134604.embeddingAlgHom L) :=
    embeddingAlgHom_bijective L
  have : Module.Finite L V := Module.Finite.of_restrictScalars_finite ℚ L V
  let eHom : (L →+* ℂ) ≃ (L →ₐ[ℚ] ℂ) :=
    { toFun := RingHom.toRatAlgHom
      invFun := AlgHom.toRingHom
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  have : Fintype (L →ₐ[ℚ] ℂ) := Fintype.ofFinite (L →ₐ[ℚ] ℂ)
  have : Fintype (L →+* ℂ) := Fintype.ofEquiv (L →ₐ[ℚ] ℂ) eHom.symm
  let r : ℕ := Module.finrank L V
  let b : Module.Basis (Fin r) L V := Module.finBasis L V
  let bQ : V ≃ₗ[ℚ] (Fin r → L) := b.equivFun.restrictScalars ℚ
  let e1 : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] (Fin r → L)) :=
    LinearEquiv.baseChange ℚ ℂ V (Fin r → L) bQ
  let e2 : (ℂ ⊗[ℚ] (Fin r → L)) ≃ₗ[ℂ] (Fin r → (ℂ ⊗[ℚ] L)) :=
    tensorPiEquiv L r
  let eL : (ℂ ⊗[ℚ] L) ≃ₗ[ℂ] ((L →+* ℂ) → ℂ) :=
    LinearEquiv.ofBijective (OMA.S_mo_134604.embeddingAlgHom L).toLinearMap hΦ_bij
  let e3 : (Fin r → (ℂ ⊗[ℚ] L)) ≃ₗ[ℂ] (Fin r → (L →+* ℂ) → ℂ) :=
    LinearEquiv.piCongrRight fun _ => eL
  let e4 : (Fin r → (L →+* ℂ) → ℂ) ≃ₗ[ℂ] ((L →+* ℂ) → (Fin r → ℂ)) :=
    swapPiEquiv L r
  let E : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] ((L →+* ℂ) → (Fin r → ℂ)) :=
    e1.trans (e2.trans (e3.trans e4))
  have hE_tmul : ∀ (z : ℂ) (v : V) (τ : L →+* ℂ) (i : Fin r),
      E (z ⊗ₜ[ℚ] v) τ i = z * τ (b.equivFun v i) := by
    intro z v τ i
    change OMA.S_mo_134604.embeddingAlgHom L (z ⊗ₜ[ℚ] b.equivFun v i) τ = z * τ (b.equivFun v i)
    exact embeddingAlgHom_tmul L z (b.equivFun v i) τ
  have hE_act : ∀ (a : L) (w : ℂ ⊗[ℚ] V) (τ : L →+* ℂ),
      E (LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w) τ = τ a • E w τ := by
    intro a w τ
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro z v
      ext i
      rw [LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply, hE_tmul, Pi.smul_apply,
        smul_eq_mul, hE_tmul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · intro x y ihx ihy
      simp [map_add, ihx, ihy, smul_add]
  let coordSub : (L →+* ℂ) → Submodule ℂ ((L →+* ℂ) → (Fin r → ℂ)) := fun σ =>
    { carrier := {g | ∀ τ, τ ≠ σ → g τ = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {g₁ g₂} h₁ h₂ τ hne => by simp [h₁ τ hne, h₂ τ hne]
      smul_mem' := fun c {g} h τ hne => by simp [h τ hne] }
  have hmem : ∀ (σ : L →+* ℂ) (w : ℂ ⊗[ℚ] V),
      w ∈ OMA.S_mo_134604.eigenspace L V σ ↔ E w ∈ coordSub σ := by
    intro σ w
    constructor
    · intro hw τ hne
      have hex : ∃ a : L, τ a ≠ σ a := by
        by_contra hall
        push Not at hall
        exact hne (RingHom.ext hall)
      obtain ⟨a, ha⟩ := hex
      have h1 : E (LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w) τ =
          E (σ a • w) τ := congrArg (fun u => E u τ) (hw a)
      rw [hE_act, map_smul, Pi.smul_apply] at h1
      have h2 : (τ a - σ a) • E w τ = 0 := by
        rw [sub_smul, h1, sub_self]
      exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)
    · intro hg a
      apply E.injective
      ext τ i
      have hτ : E (LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w) τ = τ a • E w τ :=
        hE_act a w τ
      rw [map_smul, Pi.smul_apply]
      by_cases h : τ = σ
      · subst h
        exact congrFun hτ i
      · have h0 : E w τ = 0 := hg τ h
        have hτ0 : E (LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w) τ = 0 := by
          rw [hτ, h0, smul_zero]
        simp [hτ0, h0]
  refine ⟨hΦ_bij, ?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro σ
      rw [Submodule.disjoint_def]
      intro w hwσ hwrest
      have hzero_at_σ : ∀ u ∈ ⨆ τ ≠ σ, OMA.S_mo_134604.eigenspace L V τ, E u σ = 0 := by
        let Z : Submodule ℂ (ℂ ⊗[ℚ] V) :=
          { carrier := {u | E u σ = 0}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy => by
              change E x σ = 0 at hx
              change E y σ = 0 at hy
              change E (x + y) σ = 0
              rw [map_add, Pi.add_apply, hx, hy, add_zero]
            smul_mem' := fun c {x} hx => by
              change E x σ = 0 at hx
              change E (c • x) σ = 0
              rw [map_smul, Pi.smul_apply, hx, smul_zero] }
        have hle : (⨆ τ ≠ σ, OMA.S_mo_134604.eigenspace L V τ) ≤ Z := by
          refine iSup₂_le fun τ hne u hu => ?_
          exact (hmem τ u).mp hu σ hne.symm
        exact fun u hu => hle hu
      apply E.injective
      rw [map_zero]
      ext τ i
      by_cases h : τ = σ
      · subst h
        exact congrFun (hzero_at_σ w hwrest) i
      · exact congrFun ((hmem σ w).mp hwσ τ h) i
    · rw [eq_top_iff]
      intro w _
      have hw_eq : w = ∑ σ : L →+* ℂ, E.symm (Pi.single σ (E w σ)) := by
        apply E.injective
        rw [map_sum]
        funext τ
        simp only [LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hw_eq]
      refine Submodule.sum_mem _ fun σ _ => ?_
      refine Submodule.mem_iSup_of_mem σ ?_
      rw [hmem]
      intro τ hne
      simp [hne]
  · intro σ
    let eσ : OMA.S_mo_134604.eigenspace L V σ ≃ₗ[ℂ] (Fin r → ℂ) :=
      { toFun := fun w => E w.1 σ
        invFun := fun u => ⟨E.symm (Pi.single σ u), (hmem σ _).mpr (fun τ hne => by
          simp [hne])⟩
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          apply E.injective
          rw [LinearEquiv.apply_symm_apply]
          ext τ i
          by_cases h : τ = σ
          · subst h
            simp
          · simp [h, (hmem σ w).mp hw τ h]
        right_inv := fun u => by simp }
    rw [eσ.finrank_eq, Module.finrank_pi_fintype]
    simp [r]

end OMA.P_mo_134604

theorem OMA.solution : type_of% @OMA.S_mo_134604.main :=
  OMA.P_mo_134604.main_proof
