import FormalConjectures.ErdosProblems.«619»

/-!
# The diameter-three extension bound for triangle-free graphs

The construction follows Erdős, Gyárfás and Ruszinkó, Combinatorica 18 (1998), Theorem 4.2.
-/

-- Credit: @amp2600

open SimpleGraph

lemma L1 {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    ∃ S ⊆ A, (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) ∧
      ∀ a ∈ A, a ∈ S ∨ ∃ b ∈ S, G.Adj b a := by
  classical
  obtain ⟨S, hS, hm⟩ := Finset.exists_max_image
    (A.powerset.filter fun S : Finset V => (S : Set V).Pairwise (fun a b => ¬ G.Adj a b)) Finset.card
    ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS hm
  refine ⟨S, hS.1, hS.2, fun a ha => ?_⟩
  by_contra! h
  have := hm (insert a S) ⟨Finset.insert_subset ha hS.1, by
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hS.2, fun b hb _ => ⟨fun h' => (h.2 b hb) h'.symm, h.2 b hb⟩⟩⟩
  rw [Finset.card_insert_of_notMem h.1] at this
  omega

lemma L2 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (p : V) (S : Finset V) (hfar : ∀ s ∈ S, 2 < G.edist p s)
    (hS : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b)) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ (H \ G).edgeSet.ncard ≤ S.card ∧
      ∀ s ∈ S, H.Adj p s := by
  classical
  have h2 {x s} (hs : s ∈ S) (h : G.Adj p x) (h' : G.Adj x s) : False :=
    (hfar s hs).not_ge (G.edist_triangle (v := x) |>.trans (by
      rw [edist_eq_one_iff_adj.2 h, edist_eq_one_iff_adj.2 h']; decide))
  have h3 {x y} (hx : x ∈ S) (hy : y ∈ S) : ¬ G.Adj x y := fun h => hS hx hy h.ne h
  have hp : p ∉ S := fun h => by simpa using hfar p h
  have hst {a b : V} : (fromEdgeSet ((fun s => s(p, s)) '' (S : Set V))).Adj a b ↔
      (a = p ∧ b ∈ S) ∨ (b = p ∧ a ∈ S) := by simp; grind
  refine ⟨G ⊔ fromEdgeSet ((fun s => s(p, s)) '' (S : Set V)), le_sup_left, fun t ht => ?_, ?_,
    fun s hs => (sup_adj ..).2 (.inr (hst.2 (.inl ⟨rfl, hs⟩)))⟩
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 ht
    have := fun h1 h2 h3 => hG {a, b, c} (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
    simp only [sup_adj, hst] at hab hac hbc
    grind [G.adj_comm, G.irrefl]
  · refine (Set.ncard_le_ncard (t := (fun s => s(p, s)) '' (S : Set V)) ?_
      (S.finite_toSet.image _)).trans
      ((Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S))
    rintro ⟨x, y⟩ he
    simp [hst] at he ⊢
    grind

lemma L3 {V : Type*} [Fintype V] (U : Finset V) (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ (H \ G).edgeSet.ncard ≤ U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, H.edist x y ≤ 3 := by
  classical
  induction U using Finset.strongInductionOn generalizing G with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨G, le_rfl, hG, by simp, by simp⟩
    obtain ⟨S, hSA, hS, hdom⟩ := L1 G (U.filter fun y => 2 < G.edist p y)
    obtain ⟨K, hGK, hK, hcK, hAdj⟩ := L2 G hG p S (fun y hy => (Finset.mem_filter.1 (hSA hy)).2) hS
    have hpS : p ∉ S := fun h => by simpa using (Finset.mem_filter.1 (hSA h)).2
    have hTU : insert p S ⊆ U := Finset.insert_subset hp fun y hy => (Finset.mem_filter.1 (hSA hy)).1
    obtain ⟨H, hKH, hH, hcH, hcl⟩ :=
      ih _ (Finset.sdiff_ssubset hTU ⟨p, Finset.mem_insert_self p S⟩) K hK
    have hc (y) (hy : y ∈ U) : K.edist p y ≤ 2 := by
      by_cases hya : 2 < G.edist p y
      · rcases hdom y (Finset.mem_filter.2 ⟨hy, hya⟩) with hyS | ⟨s, hs, hsy⟩
        · rw [edist_eq_one_iff_adj.2 (hAdj y hyS)]; decide
        · exact K.edist_triangle (v := s) |>.trans (by
            rw [edist_eq_one_iff_adj.2 (hAdj s hs), edist_eq_one_iff_adj.2 (hGK hsy)]; decide)
      · exact (edist_anti hGK).trans (not_lt.1 hya)
    have hT (x) (hx : x ∈ insert p S) (y) (hy : y ∈ U) : H.edist x y ≤ 3 := by
      have : K.edist x p ≤ 1 := by
        rcases Finset.mem_insert.1 hx with rfl | h
        · simp
        · exact edist_le_one_iff_adj_or_eq.2 (.inl (hAdj x h).symm)
      exact (edist_anti hKH).trans (K.edist_triangle (v := p) |>.trans
        ((add_le_add this (hc y hy)).trans_eq (by decide)))
    refine ⟨H, hGK.trans hKH, hH, ?_, fun x hx y hy => ?_⟩
    · have : (H \ G).edgeSet ⊆ (H \ K).edgeSet ∪ (K \ G).edgeSet := by
        rintro ⟨x, y⟩; simp; grind
      have := (Set.ncard_le_ncard this).trans
        ((Set.ncard_union_le _ _).trans (add_le_add hcH hcK))
      have := Finset.card_sdiff_of_subset hTU
      have := Finset.card_insert_of_notMem hpS
      have := Finset.card_le_card hTU
      omega
    · by_cases hx' : x ∈ insert p S
      · exact hT x hx' y hy
      by_cases hy' : y ∈ insert p S
      · rw [edist_comm]; exact hT y hy' x hx
      exact hcl x (Finset.mem_sdiff.2 ⟨hx, hx'⟩) y (Finset.mem_sdiff.2 ⟨hy, hy'⟩)

theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.h_three_le := by
  intro V inst G _ hG
  obtain ⟨H, hGH, hH, hb, hc⟩ := L3 Finset.univ G hG
  exact (show Erdos619.minNewEdges 3 G ≤ (H \ G).edgeSet.ncard from Nat.sInf_le ⟨H, hGH, hH, ediam_le_iff.2 fun u v => hc u (by simp) v (by simp),
    rfl⟩).trans (by simpa using hb)
