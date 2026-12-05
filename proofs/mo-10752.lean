import OMAStatements.S_mo_10752

open OMA.S_mo_10752

private def grid : Fin 4 → Fin 4 → Fin 2 :=
  ![![1,1,1,0], ![1,1,0,1], ![0,1,0,0], ![1,0,0,0]]

private def torus (i j : ZMod 4) : Fin 2 :=
  grid ⟨i.val, ZMod.val_lt i⟩ ⟨j.val, ZMod.val_lt j⟩

theorem OMA.solution : type_of% @OMA.S_mo_10752.main := by
  constructor
  · refine ⟨torus, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
    · unfold Function.Injective window torus grid
      decide +kernel
    · simp [ZMod.card]
  · intro r c h w q _ _ a ha
    have hcard := Fintype.card_congr (Equiv.ofBijective _ ha)
    simpa [ZMod.card, Fintype.card_fun, ← pow_mul, Nat.mul_comm w h] using hcard