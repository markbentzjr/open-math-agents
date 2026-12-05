import FormalConjectures.ErdosProblems.«151»

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.cliqueFree_three := λ n G g => by
  have ⟨I, i, r⟩ := (Nat.sSup_mem ⟨0, λ _ _ => ⟨∅, by simp, rfl⟩⟩
    ⟨_, λ _ h => let ⟨s, i⟩ := h G g; i.2 ▸ s.card_le_univ⟩ :
    Erdos151.H n ∈ _) G g
  refine Nat.sInf_le ⟨Iᶜ, λ t ⟨⟨c, _⟩, d⟩ => ?_, by simp [I.card_compl, r]; rfl⟩
  simp
  by_contra! h
  have ⟨_, p, _, q, e⟩ := Finset.one_lt_card.1 d
  exact i.mono h p q e (c p q e)
