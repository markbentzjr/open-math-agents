import OMAStatements.S_mo_490545

open OMA.S_mo_490545

theorem OMA.solution : type_of% @OMA.S_mo_490545.main := by
  intro n k hk1 hkn F hF
  have : NeZero n := ⟨by omega⟩
  let toEmb : F × ZMod n → (Fin k ↪ ZMod n) := fun ⟨⟨σ, _⟩, i⟩ =>
    ⟨window k σ i, fun j₁ j₂ hj => by
      have h1 : i + (j₁ : ℕ) = i + (j₂ : ℕ) := σ.injective hj
      have h2 : ((j₁ : ℕ) : ZMod n) = ((j₂ : ℕ) : ZMod n) := add_left_cancel h1
      have h3 : ((j₁ : ℕ) : ZMod n).val = ((j₂ : ℕ) : ZMod n).val := congrArg ZMod.val h2
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hkn),
        Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hkn)] at h3
      exact Fin.ext h3⟩
  have hinj : Function.Injective toEmb := by
    rintro ⟨⟨σ, hσ⟩, i⟩ ⟨⟨τ, hτ⟩, j⟩ h
    have hw : window k σ i = window k τ j := congrArg DFunLike.coe h
    have hστ : σ = τ := by
      by_contra hne
      exact hF σ hσ τ hτ hne i j hw
    subst hστ
    have h0 : window k σ i ⟨0, hk1⟩ = window k σ j ⟨0, hk1⟩ := congrFun hw ⟨0, hk1⟩
    simp only [window, Nat.cast_zero, add_zero] at h0
    have hij : i = j := σ.injective h0
    subst hij
    rfl
  have hcard := Fintype.card_le_of_injective toEmb hinj
  rw [Fintype.card_prod, Fintype.card_coe, ZMod.card n, Fintype.card_embedding_eq,
    ZMod.card n, Fintype.card_fin, mul_comm] at hcard
  exact hcard
