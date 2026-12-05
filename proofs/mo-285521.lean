import OMAStatements.S_mo_285521
import Mathlib

/-! Proof. Send `x : V → A` to its fibres `s ↦ {v | x v = s}`; exactly one fibre contains each
vertex, namely the one for `x v`. The inverse picks, at each vertex, the unique symbol whose
predicate holds. Then `v ∈ (e x) s ↔ x v = s` by definition, and since `σ '' S = σ.symm ⁻¹' S`, the
fibres of `y` are the `σ`-images of the fibres of `x` exactly when `y = x ∘ σ.symm`. -/

open OMA.S_mo_285521 in
theorem OMA.solution : type_of% @OMA.S_mo_285521.main := by
  intro V A
  refine ⟨{ toFun := fun x => ⟨fun s => {v | x v = s}, fun v => ⟨x v, rfl, fun s hs => hs.symm⟩⟩
            invFun := fun P v => (P.2 v).choose
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_⟩
  · intro x
    funext v
    exact (Exists.choose_spec (⟨x v, rfl, fun s hs => hs.symm⟩ : ∃! s, x v = s)).1.symm
  · intro P
    apply Subtype.ext
    funext s
    ext v
    show (P.2 v).choose = s ↔ v ∈ P.1 s
    constructor
    · rintro rfl
      exact (P.2 v).choose_spec.1
    · intro hv
      exact ((P.2 v).choose_spec.2 s hv).symm
  · intro x s v
    exact Iff.rfl
  · intro σ x y
    show (∀ s, {v | y v = s} = σ '' {v | x v = s}) ↔ y = x ∘ σ.symm
    constructor
    · intro h
      funext v
      have hv : v ∈ σ '' {w | x w = y v} := by rw [← h (y v)]; rfl
      obtain ⟨w, hw, rfl⟩ := hv
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact hw.symm
    · rintro rfl s
      ext v
      constructor
      · intro hv
        exact ⟨σ.symm v, hv, σ.apply_symm_apply v⟩
      · rintro ⟨w, hw, rfl⟩
        show x (σ.symm (σ w)) = s
        rw [σ.symm_apply_apply]
        exact hw
