import OMAStatements.S_mo_258917

open TensorProduct OMA.S_mo_258917

theorem OMA.solution : type_of% @OMA.S_mo_258917.main := by
  intro k H _ _ _ _ V _ _ ρ ⟨hco, hcu⟩
  -- `Φ = id_V ⊗ (id_H ⊗ ε)`, followed by `H ⊗ k ≅ H`
  let Φ : V ⊗[k] (H ⊗[k] H) →ₗ[k] V ⊗[k] H :=
    ((TensorProduct.rid k H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := H)).lTensor H).lTensor V
  -- `ψ = id_V ⊗ ε`, followed by `V ⊗ k ≅ V`
  let ψ : V ⊗[k] H →ₗ[k] V :=
    (TensorProduct.rid k V).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := H)).lTensor V
  have h1 : ∀ x : V ⊗[k] H, Φ ((Coalgebra.comul (R := k) (A := H)).lTensor V x) = x := by
    intro x
    have hc : ((TensorProduct.rid k H).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor H) ∘ₗ Coalgebra.comul (R := k) (A := H) =
        LinearMap.id := by
      rw [LinearMap.comp_assoc, Coalgebra.lTensor_counit_comp_comul]
      ext h
      simp
    change (((TensorProduct.rid k H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := H)).lTensor H).lTensor V ∘ₗ
        (Coalgebra.comul (R := k) (A := H)).lTensor V) x = x
    rw [← LinearMap.lTensor_comp, hc, LinearMap.lTensor_id, LinearMap.id_apply]
  have h2 : ∀ (t : V ⊗[k] H) (h : H),
      Φ (TensorProduct.assoc k V H H (t ⊗ₜ h)) = Coalgebra.counit (R := k) (A := H) h • t := by
    intro t h
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [Φ, TensorProduct.tmul_smul]
    | add a b ha hb => rw [add_tmul, map_add, map_add, ha, hb, smul_add]
  have h3 : ∀ x : V ⊗[k] H,
      Φ (TensorProduct.assoc k V H H (ρ.rTensor H x)) = ρ (ψ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v h =>
      rw [LinearMap.rTensor_tmul, h2]
      simp [ψ]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add]
  have hψ : ∀ v, ψ (ρ v) = v := by
    intro v
    have := LinearMap.congr_fun hcu v
    simp only [LinearMap.comp_apply] at this
    simp [ψ, this]
  have hinj : Function.Injective ρ := Function.LeftInverse.injective hψ
  have hrange : LinearMap.range ρ = cotensor ρ (Coalgebra.comul (R := k) (A := H)) := by
    ext x
    simp only [LinearMap.mem_range, cotensor, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, sub_eq_zero]
    constructor
    · rintro ⟨v, rfl⟩
      exact LinearMap.congr_fun hco v
    · intro hx
      refine ⟨ψ x, ?_⟩
      rw [← h3, hx, h1]
  exact ⟨((LinearEquiv.ofInjective ρ hinj).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩
