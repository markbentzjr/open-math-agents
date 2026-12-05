import FormalConjectures.ErdosProblems.«1008»

/-!
In a four-cycle-free bipartite graph, choose one incident edge per nonisolated
right vertex. Assign that edge to the vertex and every other edge at that
vertex to the unordered pair of its left endpoint and the chosen left endpoint.
Two distinct right vertices sharing a pair would give a four-cycle.
-/

open SimpleGraph
open scoped SimpleGraph

namespace FolkmanBound

private lemma four_cycle {A B : Type*} {G : SimpleGraph (A ⊕ B)}
    {a a' : A} {b b' : B} (ha : a ≠ a') (hb : b ≠ b')
    (h₁ : G.Adj (.inl a) (.inr b)) (h₂ : G.Adj (.inl a') (.inr b))
    (h₃ : G.Adj (.inl a) (.inr b')) (h₄ : G.Adj (.inl a') (.inr b')) :
    cycleGraph 4 ⊑ G := by
  refine ⟨⟨(![.inl a, .inr b, .inl a', .inr b'] : Fin 4 → A ⊕ B), ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp_all [adj_comm]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private def pe {A B : Type*} (p : A × B) : Sym2 (A ⊕ B) := s(.inl p.1, .inr p.2)

private lemma pe_inj {A B : Type*} : Function.Injective (@pe A B) := fun p q h => by
  simpa [pe, Prod.ext_iff] using h

private lemma complete_count {A B : Type*} [Finite A] [Finite B] :
    (completeBipartiteGraph A B).edgeSet.ncard = Nat.card A * Nat.card B := by
  rw [edgeSet_completeBipartiteGraph]
  change (Set.range (@pe A B)).ncard = _
  rw [Set.ncard_range_of_injective pe_inj, Nat.card_prod]

private lemma edge_bound {A B : Type*} [Finite A] [Finite B]
    (G : SimpleGraph (A ⊕ B)) (hG : G ≤ completeBipartiteGraph A B)
    (hfree : ¬ cycleGraph 4 ⊑ G) :
    G.edgeSet.ncard ≤ Nat.card B + (Nat.card A).choose 2 := by
  classical
  let E : Set (A × B) := pe ⁻¹' G.edgeSet
  have hn (p : E) : ∃ a, G.Adj (.inl a) (.inr p.val.2) := ⟨p.val.1, p.prop⟩
  let pv (p : E) : A := (hn p).choose
  have hpv (p : E) : G.Adj (.inl (pv p)) (.inr p.val.2) := (hn p).choose_spec
  have sp (p q : E) (h : p.val.2 = q.val.2) : pv p = pv q := by simp only [pv, h]
  let enc (p : E) : B ⊕ {e : Sym2 A // ¬ e.IsDiag} :=
    if hp : p.val.1 = pv p then .inl p.val.2
    else .inr ⟨s(p.val.1, pv p), fun h => hp (Sym2.mk_isDiag_iff.mp h)⟩
  have hinj : Function.Injective enc := by
    intro p q h
    by_cases hp : p.val.1 = pv p <;> by_cases hq : q.val.1 = pv q <;> simp [enc, hp, hq] at h
    · exact Subtype.ext (Prod.ext (hp.trans ((sp p q h).trans hq.symm)) h)
    · have hb : p.val.2 = q.val.2 := by
        by_contra hne
        apply hfree
        rcases h with ⟨ha, hr⟩ | ⟨ha, hr⟩
        · exact four_cycle hp hne p.prop (hpv p) (by rw [ha]; exact q.prop) (by rw [hr]; exact hpv q)
        · exact four_cycle hp hne p.prop (hpv p) (by rw [ha]; exact hpv q) (by rw [hr]; exact q.prop)
      rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Subtype.ext (Prod.ext ha hb)
      · exact (hp (ha.trans (sp p q hb).symm)).elim
  have hcard : Nat.card E = G.edgeSet.ncard :=
    Set.ncard_preimage_of_injective_subset_range pe_inj (by
      rw [show Set.range (@pe A B) = (completeBipartiteGraph A B).edgeSet from
        edgeSet_completeBipartiteGraph.symm]
      exact edgeSet_mono hG)
  simpa only [hcard, Nat.card_sum, Sym2.natCard_subtype_not_diag] using
    Nat.card_le_card_of_injective enc hinj

end FolkmanBound

theorem OMA.solution : type_of% @Erdos1008.erdos_1008.variants.three_quarters := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / c)
  have hcm : 2 < c * (m : ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ hc).mp hm
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
  let G := completeBipartiteGraph (Fin (m ^ 4)) (Fin (m ^ 8))
  obtain ⟨H, hHG, hfree, hlarge⟩ := h _ G
  have hbound : H.edgeSet.ncard ≤ 2 * m ^ 8 := by
    have hp := Nat.choose_le_pow (m ^ 4) 2
    rw [← pow_mul] at hp
    change (m ^ 4).choose 2 ≤ m ^ 8 at hp
    have := FolkmanBound.edge_bound H hHG hfree
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  have hcount : G.edgeSet.ncard = m ^ 12 := by
    simp only [G, FolkmanBound.complete_count, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
  have hpow : (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) = (m : ℝ) ^ 9 := by
    rw [hcount, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg m),
      show ((12 : ℕ) : ℝ) * (3 / 4) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow] at hlarge
  have hsmall : (H.edgeSet.ncard : ℝ) ≤ 2 * (m : ℝ) ^ 8 := by exact_mod_cast hbound
  have := mul_lt_mul_of_pos_right hcm (pow_pos hmpos 8)
  rw [mul_assoc, ← pow_succ'] at this
  exact this.not_ge (hlarge.trans hsmall)
