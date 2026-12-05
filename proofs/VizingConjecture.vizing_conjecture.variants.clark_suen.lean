import FormalConjectures.Wikipedia.VizingConjecture

/-! The Clark–Suen inequality `γ(G) γ(H) ≤ 2 γ(G □ H)`, by the original double counting.
Fix a minimum dominating set `U` of `G` and send each vertex `x` of `G` to a dominator
`c x ∈ U`. For `u ∈ U` let `P u` be the projection to `H` of the part of `D` lying over the cell
of `u`, and `Q u` the vertices of `H` not dominated by `P u`. Then `|P u| + |Q u| ≥ γ(H)`,
`∑ |P u| ≤ |D|` and `∑ |Q u| ≤ |D|`. -/

open SimpleGraph Finset

namespace OMA

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def P (D : Finset (α × β)) (c : α → α) (u : α) : Finset β :=
  (D.filter (fun p => c p.1 = u)).image Prod.snd

def Q (H : SimpleGraph β) [DecidableRel H.Adj] (D : Finset (α × β)) (c : α → α) (u : α) :
    Finset β :=
  univ.filter (fun y => y ∉ P D c u ∧ ∀ z ∈ P D c u, ¬ H.Adj y z)

lemma key (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel H.Adj]
    (D : Finset (α × β)) (hD : (G □ H).IsDominating (D : Set (α × β))) (U : Finset α)
    (hU : G.IsDominating (U : Set α)) (hUmin : G.dominationNumber = U.card) :
    U.card * H.dominationNumber ≤ 2 * D.card := by
  have hc : ∀ x, ∃ u, u ∈ U ∧ (x = u ∨ G.Adj x u) := fun x =>
    (hU x).elim (fun h => ⟨x, mem_coe.1 h, .inl rfl⟩) fun ⟨w, hw, h⟩ => ⟨w, mem_coe.1 hw, .inr h⟩
  choose c hcU hcA using hc
  have s1 (u : α) : H.dominationNumber ≤ (P D c u).card + (Q H D c u).card := by
    refine (dominationNumber_le_of_isDominating H (P D c u ∪ Q H D c u) fun y => ?_).trans
      (card_union_le _ _)
    by_cases h1 : y ∈ P D c u
    · exact .inl (mem_coe.2 (mem_union_left _ h1))
    · by_cases h2 : ∃ z ∈ P D c u, H.Adj y z
      · obtain ⟨z, hz, h⟩ := h2
        exact .inr ⟨z, mem_coe.2 (mem_union_left _ hz), h⟩
      · exact .inl (mem_coe.2 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1,
          fun z hz h => h2 ⟨z, hz, h⟩⟩)))
  have s2 : ∑ u ∈ U, (P D c u).card ≤ D.card :=
    (sum_le_sum fun u _ => card_image_le).trans (card_eq_sum_card_fiberwise fun p _ => hcU p.1).ge
  have s3 (y : β) : (U.filter (fun u => y ∉ P D c u ∧ ∀ z ∈ P D c u, ¬ H.Adj y z)).card ≤
      (D.filter (fun p => p.2 = y)).card := by
    set F := D.filter (fun p => p.2 = y)
    set T := U.filter (fun u => y ∉ P D c u ∧ ∀ z ∈ P D c u, ¬ H.Adj y z)
    have hdom : G.IsDominating (↑(F.image Prod.fst ∪ (U \ T)) : Set α) := fun x => by
      by_cases hx : c x ∈ T
      · obtain ⟨hyP, hyA⟩ := (mem_filter.1 hx).2
        rcases hD (x, y) with h | ⟨⟨w, z⟩, hw, hadj⟩
        · exact (hyP (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)).elim
        · rcases boxProd_adj.1 hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
          · exact .inr ⟨w, mem_coe.2 (mem_union_left _ (mem_image.2
              ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, hyz.symm⟩, rfl⟩)), hxw⟩
          · exact (hyA z (mem_image.2 ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, congrArg c hxw.symm⟩, rfl⟩) hyz).elim
      · have hmem : c x ∈ U \ T := mem_sdiff.2 ⟨hcU x, hx⟩
        rcases hcA x with h | h
        · exact .inl (mem_coe.2 (mem_union_right _ (by rw [h]; exact hmem)))
        · exact .inr ⟨c x, mem_coe.2 (mem_union_right _ hmem), h⟩
    have := dominationNumber_le_of_isDominating G _ hdom
    have := card_union_le (F.image Prod.fst) (U \ T)
    have : (U \ T).card + T.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ U)
    have : (F.image Prod.fst).card ≤ F.card := card_image_le
    omega
  have s4 : ∑ u ∈ U, (Q H D c u).card ≤ D.card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans_le
      ((sum_le_sum fun y _ => s3 y).trans (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).ge)
  have h1 := sum_le_sum (s := U) fun u _ => s1 u
  rw [sum_const, smul_eq_mul, sum_add_distrib] at h1
  omega

end OMA

theorem OMA.solution : type_of% @VizingConjecture.vizing_conjecture.variants.clark_suen := by
  intro α β _ _ _ _ G H
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  obtain ⟨U, hU, hUc⟩ := exists_isNDominatingSet_dominationNumber G
  have h := OMA.key G H D hD U hU hUc.symm
  rw [hDc, hUc] at h
  exact h
