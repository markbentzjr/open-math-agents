import FormalConjectures.ErdosProblems.«619»

-- Problem: Erdős Problem 619 — add edges diam three
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/619.lean:88 (declaration Erdos619.erdos_619.variants.add_edges_diam_three)
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: a maximal triangle-free supergraph has diameter at most 2.

open SimpleGraph

theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.add_edges_diam_three := by
  intro V _ G hG hG'
  classical
  obtain ⟨H, hGH, hm⟩ := (Set.toFinite {H : SimpleGraph V | G ≤ H ∧ H.CliqueFree 3}).exists_le_maximal
    (show G ∈ {H : SimpleGraph V | G ≤ H ∧ H.CliqueFree 3} from ⟨le_rfl, hG'⟩)
  refine ⟨H, hGH, hm.1.2, ediam_le_iff.2 fun u v => ?_⟩
  by_cases e : u = v
  · simp [e]
  by_cases a : H.Adj u v
  · simp [edist_eq_one_iff_adj.2 a]
  obtain ⟨s, hu, hv, h1, h2⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2)
    ⟨hm.1.2, fun K hK hHK => hm.2 ⟨hGH.trans hHK, hK⟩ hHK⟩ e a
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (by simpa [Finset.card_insert_of_notMem hu] using h1.2)
  simp [isNClique_iff, isClique_iff, Set.Pairwise] at h1 h2
  simp at hu hv
  refine (H.edist_triangle (v := w)).trans ?_
  rw [edist_eq_one_iff_adj.2 (h1.1.1 hu), edist_eq_one_iff_adj.2 (h2.1.1 hv).symm]
  norm_num
