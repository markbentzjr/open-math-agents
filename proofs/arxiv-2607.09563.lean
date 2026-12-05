import OMAStatements.S_arxiv_2607_09563

open scoped BigOperators

namespace BinghamUnicyclic

/-! ## Section 1: Chromatic Truncation Helpers and Modular Relations -/

noncomputable def chrom {α : Type*} [Fintype α] (q : ℕ) (G : SimpleGraph α) :
    MvPolynomial (Fin q) ℕ :=
  ∑ f : G.Coloring (Fin q), ∏ v : α, MvPolynomial.X (f v)

lemma chrom_eq_chromaticTruncation {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) :
    chrom q G = OMA.S_arxiv_2607_09563.chromaticTruncation q G := rfl

lemma mvpoly_add_right_cancel {q : ℕ} {a b c : MvPolynomial (Fin q) ℕ}
    (h : a + c = b + c) : a = b := by
  ext m
  have hm := congrArg (MvPolynomial.coeff m) h
  simp only [MvPolynomial.coeff_add] at hm
  exact Nat.add_right_cancel hm

lemma chrom_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (q : ℕ) :
    chrom q G = chrom q H := by
  classical
  unfold chrom
  let eqv : G.Coloring (Fin q) ≃ H.Coloring (Fin q) :=
    { toFun := fun f => f.comp e.symm.toHom
      invFun := fun g => g.comp e.toHom
      left_inv := fun f => by ext v; simp
      right_inv := fun g => by ext v; simp }
  refine Fintype.sum_equiv eqv _ _ fun f => ?_
  refine Fintype.prod_equiv e.toEquiv _ _ fun v => ?_
  simp [eqv]

lemma chrom_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (G : SimpleGraph α) :
    chrom q G =
      @Finset.sum (α → Fin q) (MvPolynomial (Fin q) ℕ) _ Finset.univ
        (fun f => @ite _ (∀ x y, G.Adj x y → f x ≠ f y) (Classical.propDecidable _)
          (∏ v : α, MvPolynomial.X (f v)) 0) := by
  classical
  unfold chrom
  let P : (α → Fin q) → Prop := fun f => ∀ x y, G.Adj x y → f x ≠ f y
  let eqv : G.Coloring (Fin q) ≃ { f : α → Fin q // P f } :=
    { toFun := fun f => ⟨fun v => f v, fun _ _ h => f.valid h⟩
      invFun := fun f => SimpleGraph.Coloring.mk f.1 (fun {x y} h => f.2 x y h)
      left_inv := fun f => by ext v; rfl
      right_inv := fun f => by ext v; rfl }
  rw [Fintype.sum_equiv eqv (fun f : G.Coloring (Fin q) => ∏ v : α, MvPolynomial.X (f v))
    (fun f : { f : α → Fin q // P f } => ∏ v : α, MvPolynomial.X (f.1 v)) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp)
    (fun f => ∏ v : α, MvPolynomial.X (f v))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : P f <;> simp [P, hf]

def addEdge {α : Type*} (G : SimpleGraph α) (u v : α) : SimpleGraph α :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

lemma addEdge_adj {α : Type*} (G : SimpleGraph α) (u v x y : α) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ (s(x, y) = s(u, v) ∧ x ≠ y) := by
  simp [addEdge, SimpleGraph.fromEdgeSet_adj]

lemma addEdge_fromEdgeSet {α : Type*} (S : Set (Sym2 α)) (u v : α) :
    addEdge (SimpleGraph.fromEdgeSet S) u v = SimpleGraph.fromEdgeSet (insert s(u, v) S) := by
  ext x y
  simp only [addEdge_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff]
  tauto

lemma valid_addEdge_iff {α : Type*} {G : SimpleGraph α} {u v : α} (huv : u ≠ v)
    {q : ℕ} (f : α → Fin q) :
    (∀ x y, (addEdge G u v).Adj x y → f x ≠ f y) ↔
      (∀ x y, G.Adj x y → f x ≠ f y) ∧ f u ≠ f v := by
  constructor
  · intro h
    refine ⟨fun x y hxy => h x y ((addEdge_adj G u v x y).mpr (Or.inl hxy)),
            h u v ((addEdge_adj G u v u v).mpr (Or.inr ⟨rfl, huv⟩))⟩
  · rintro ⟨hG, hfu⟩ x y hxy
    rcases (addEdge_adj G u v x y).mp hxy with h1 | ⟨h2, _⟩
    · exact hG x y h1
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfu
      · exact hfu.symm

lemma chrom_slide {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (F : SimpleGraph α)
    {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    chrom q (addEdge (addEdge F u v) v w) + chrom q (addEdge F u w) =
      chrom q (addEdge (addEdge F u w) v w) + chrom q (addEdge F u v) := by
  classical
  simp only [chrom_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [valid_addEdge_iff huv, valid_addEdge_iff hvw, valid_addEdge_iff huw]
  by_cases hF : ∀ x y, F.Adj x y → f x ≠ f y
  · by_cases h1 : f v = f w
    · simp [h1]
    · by_cases h2 : f u = f v <;> by_cases h3 : f u = f w <;> simp [h1, h2, h3, add_comm]
  · simp [hF]

lemma chrom_triangle_del {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (F : SimpleGraph α)
    {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    chrom q (addEdge (addEdge (addEdge F u v) v w) u w) + chrom q (addEdge F u w) =
      chrom q (addEdge (addEdge F u v) u w) + chrom q (addEdge (addEdge F v w) u w) := by
  classical
  simp only [chrom_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [valid_addEdge_iff huv, valid_addEdge_iff hvw, valid_addEdge_iff huw]
  by_cases hF : ∀ x y, F.Adj x y → f x ≠ f y
  · by_cases h3 : f u = f w
    · simp [h3]
    · by_cases h1 : f u = f v
      · have h2 : f v ≠ f w := by rw [← h1]; exact h3
        simp [h1, h2]
      · by_cases h2 : f v = f w
        · simp [h2, h3]
        · simp [h1, h2, h3]
  · simp [hF]

lemma chrom_slide_edgeSet {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (S : Set (Sym2 α))
    {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    chrom q (SimpleGraph.fromEdgeSet (insert s(v, w) (insert s(u, v) S))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) S)) =
    chrom q (SimpleGraph.fromEdgeSet (insert s(v, w) (insert s(u, w) S))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, v) S)) := by
  have h := chrom_slide q (SimpleGraph.fromEdgeSet S) huv hvw huw
  simpa only [addEdge_fromEdgeSet] using h

lemma chrom_triangle_del_edgeSet {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (S : Set (Sym2 α))
    {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) (insert s(v, w) (insert s(u, v) S)))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) S)) =
    chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) (insert s(u, v) S))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) (insert s(v, w) S))) := by
  have h := chrom_triangle_del q (SimpleGraph.fromEdgeSet S) huv hvw huw
  simpa only [addEdge_fromEdgeSet] using h

def isoOfSym2 {α β : Type*} (S₁ : Set (Sym2 α)) (S₂ : Set (Sym2 β))
    (e : α ≃ β)
    (h1 : ∀ p ∈ S₁, Sym2.map e p ∈ S₂)
    (h2 : ∀ q ∈ S₂, Sym2.map e.symm q ∈ S₁) :
    SimpleGraph.fromEdgeSet S₁ ≃g SimpleGraph.fromEdgeSet S₂ where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj, e.injective.ne_iff]
    constructor
    · rintro ⟨hab, hne⟩
      have h := h2 s(e a, e b) hab
      simp only [Sym2.map_mk, Equiv.symm_apply_apply] at h
      exact ⟨h, hne⟩
    · rintro ⟨hab, hne⟩
      have h := h1 s(a, b) hab
      simp only [Sym2.map_mk] at h
      exact ⟨h, hne⟩

/-! ## Section 2: Unicyclic Transport and General Peeling + Cycle Girth Lemma -/

def UnicyclicOfGirthOn {α : Type*} [Fintype α] (G : SimpleGraph α) (c : ℕ) : Prop :=
  G.Connected ∧ G.edgeSet.ncard = Fintype.card α ∧ G.girth = c

lemma transport_to_fin {α : Type*} [Fintype α] {c : ℕ}
    (G H : SimpleGraph α)
    (hG : UnicyclicOfGirthOn G c)
    (hH : UnicyclicOfGirthOn H c)
    (hneq : ¬ Nonempty (G ≃g H))
    (hchrom : ∀ q : ℕ, chrom q G = chrom q H) :
    ∃ (n : ℕ) (G' H' : SimpleGraph (Fin n)),
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth G' c ∧
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth H' c ∧
      ¬ Nonempty (G' ≃g H') ∧
      ∀ q : ℕ, OMA.S_arxiv_2607_09563.chromaticTruncation q G' =
        OMA.S_arxiv_2607_09563.chromaticTruncation q H' := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let G' : SimpleGraph (Fin (Fintype.card α)) := SimpleGraph.comap e.symm G
  let H' : SimpleGraph (Fin (Fintype.card α)) := SimpleGraph.comap e.symm H
  have eG : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  have eH : H ≃g H' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [H'] }
  refine ⟨Fintype.card α, G', H', ?_, ?_, ?_, ?_⟩
  · refine ⟨eG.connected_iff.mp hG.1, ?_, ?_⟩
    · calc G'.edgeSet.ncard = G.edgeSet.ncard := by
            rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
            exact Nat.card_congr eG.mapEdgeSet.symm
        _ = Fintype.card α := hG.2.1
    · rw [← eG.girth_eq, hG.2.2]
  · refine ⟨eH.connected_iff.mp hH.1, ?_, ?_⟩
    · calc H'.edgeSet.ncard = H.edgeSet.ncard := by
            rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
            exact Nat.card_congr eH.mapEdgeSet.symm
        _ = Fintype.card α := hH.2.1
    · rw [← eH.girth_eq, hH.2.2]
  · rintro ⟨φ⟩
    exact hneq ⟨eG.trans (φ.trans eH.symm)⟩
  · intro q
    rw [← chrom_eq_chromaticTruncation, ← chrom_eq_chromaticTruncation]
    rw [← chrom_congr eG q, ← chrom_congr eH q]
    exact hchrom q

lemma walk_isCycle_three_le_length {α : Type*} {G : SimpleGraph α} {a : α}
    {w : G.Walk a a} (hw : w.IsCycle) : 3 ≤ w.length := by
  obtain ⟨htrail, hne, _⟩ := (SimpleGraph.Walk.isCycle_def w).mp hw
  have hpos : 0 < w.length := by
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  by_contra hlt
  have hle : w.length ≤ 2 := by omega
  interval_cases hlen : w.length
  · have hadj := w.adj_getVert_succ (i := 0) (by omega)
    rw [SimpleGraph.Walk.getVert_zero, show (0 + 1 : ℕ) = w.length by omega,
      SimpleGraph.Walk.getVert_length] at hadj
    exact G.ne_of_adj hadj rfl
  · have hnodup : w.edges.Nodup := htrail.edges_nodup
    have h0 : 0 < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have h1 : 1 < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have hne_e : w.edges[0]'h0 ≠ w.edges[1]'h1 := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) heq
      simp at this
    rw [SimpleGraph.Walk.getElem_edges h0, SimpleGraph.Walk.getElem_edges h1] at hne_e
    have h2 : w.getVert 2 = w.getVert 0 := by
      rw [show (2 : ℕ) = w.length by omega, SimpleGraph.Walk.getVert_length,
        SimpleGraph.Walk.getVert_zero]
    rw [h2, Sym2.eq_swap] at hne_e
    exact hne_e rfl

lemma walk_isCycle_getVert_ne_add_two {α : Type*} {G : SimpleGraph α} {a : α}
    {w : G.Walk a a} (hw : w.IsCycle) {i : ℕ} (hi : i + 1 < w.length) :
    w.getVert i ≠ w.getVert (i + 2) := by
  obtain ⟨htrail, _, _⟩ := (SimpleGraph.Walk.isCycle_def w).mp hw
  have hnodup : w.edges.Nodup := htrail.edges_nodup
  have h0 : i < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
  have h1 : i + 1 < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
  intro heq
  have hne_e : w.edges[i]'h0 ≠ w.edges[i + 1]'h1 := by
    intro heq'
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i, h0⟩) (a₂ := ⟨i + 1, h1⟩) heq'
    simp at this
  rw [SimpleGraph.Walk.getElem_edges h0, SimpleGraph.Walk.getElem_edges h1] at hne_e
  rw [← heq, Sym2.eq_swap] at hne_e
  exact hne_e rfl

lemma walk_isCycle_first_ne_last {α : Type*} {G : SimpleGraph α} {a : α}
    {w : G.Walk a a} (hw : w.IsCycle) :
    w.getVert 1 ≠ w.getVert (w.length - 1) := by
  have h3 := walk_isCycle_three_le_length hw
  obtain ⟨htrail, _, _⟩ := (SimpleGraph.Walk.isCycle_def w).mp hw
  have hnodup : w.edges.Nodup := htrail.edges_nodup
  have h0 : 0 < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
  have h1 : w.length - 1 < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
  intro heq
  have hne_e : w.edges[0]'h0 ≠ w.edges[w.length - 1]'h1 := by
    intro heq'
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨0, h0⟩) (a₂ := ⟨w.length - 1, h1⟩) heq'
    have h01 : (0 : ℕ) = w.length - 1 := congrArg Fin.val this
    omega
  rw [SimpleGraph.Walk.getElem_edges h0, SimpleGraph.Walk.getElem_edges h1] at hne_e
  have hlast : w.length - 1 + 1 = w.length := by omega
  rw [hlast, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero, ← heq,
    Sym2.eq_swap] at hne_e
  exact hne_e rfl

lemma build_cyc_path {α : Type*} {G : SimpleGraph α} {c : ℕ} (hc : 3 ≤ c)
    (cyc : Fin c → α)
    (hadj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (k : ℕ) (hk : k < c) :
    ∃ p : G.Walk (cyc ⟨k, hk⟩) (cyc ⟨0, by omega⟩),
      p.length = c - k ∧
      p.support.tail = (List.range (c - k)).map (fun j => cyc ⟨(k + j + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
  induction hk_rem : c - k generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hlast : k + 1 = c
    · have hm : m = 0 := by omega
      subst hm
      have h0 : (k + 1) % c = 0 := by rw [hlast, Nat.mod_self]
      have hedge : G.Adj (cyc ⟨k, hk⟩) (cyc ⟨0, by omega⟩) := by
        simpa [h0] using hadj ⟨k, hk⟩
      refine ⟨SimpleGraph.Walk.cons hedge SimpleGraph.Walk.nil, by simp, ?_⟩
      simp [h0]
    · have hk1 : k + 1 < c := by omega
      have hmod : (k + 1) % c = k + 1 := Nat.mod_eq_of_lt hk1
      have hedge : G.Adj (cyc ⟨k, hk⟩) (cyc ⟨k + 1, hk1⟩) := by
        simpa [hmod] using hadj ⟨k, hk⟩
      obtain ⟨q, hqlen, hqsupp⟩ := ih (k + 1) hk1 (by omega)
      refine ⟨SimpleGraph.Walk.cons hedge q, by simp [hqlen], ?_⟩
      have hsupp_eq : (SimpleGraph.Walk.cons hedge q).support.tail = q.support := rfl
      rw [hsupp_eq, ← SimpleGraph.Walk.cons_tail_support q, hqsupp]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · congr 1; ext; simp [hmod]
      · refine List.map_congr_left fun j _ => ?_
        congr 1; ext; dsimp; congr 1; omega

lemma girth_eq_of_peeling {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    {c : ℕ} (hc : 3 ≤ c)
    (cyc : Fin c → α) (hcyc_inj : Function.Injective cyc)
    (hcyc_adj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (rank : α → ℕ) (parent : α → α)
    (hrank0 : ∀ x, rank x = 0 ↔ ∃ i : Fin c, x = cyc i)
    (hpeel : ∀ x y, 0 < rank x → G.Adj x y → rank y ≤ rank x → y = parent x)
    (hcyc_only : ∀ i j : Fin c, G.Adj (cyc i) (cyc j) →
      (j.val : ZMod c) = (i.val : ZMod c) + 1 ∨ (j.val : ZMod c) = (i.val : ZMod c) - 1) :
    G.girth = c := by
  have : NeZero c := ⟨by omega⟩
  have hegirth : G.egirth = c := by
    apply le_antisymm
    · -- Upper bound: exhibit the c-cycle
      obtain ⟨w, hwlen, hwsupp⟩ := build_cyc_path hc cyc hcyc_adj 0 (by omega)
      have hwlen' : w.length = c := by simpa using hwlen
      have hwsupp' : w.support.tail =
          (List.range c).map (fun j => cyc ⟨(j + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
        simpa using hwsupp
      have hnodup_supp : w.support.tail.Nodup := by
        rw [hwsupp']
        refine List.Nodup.map_on ?_ List.nodup_range
        intro j1 hj1 j2 hj2 heq
        rw [List.mem_range] at hj1 hj2
        have hfin := hcyc_inj heq
        have hval : (j1 + 1) % c = (j2 + 1) % c := congrArg Fin.val hfin
        have h1 : (j1 + 1) % c = if j1 + 1 = c then 0 else j1 + 1 := by
          split_ifs with h
          · rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        have h2 : (j2 + 1) % c = if j2 + 1 = c then 0 else j2 + 1 := by
          split_ifs with h
          · rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hval
        split_ifs at hval <;> omega
      have hgetVert : ∀ t ≤ c,
          w.getVert t = cyc ⟨t % c, Nat.mod_lt _ (by omega)⟩ := by
        intro t ht
        cases t with
        | zero =>
          rw [SimpleGraph.Walk.getVert_zero]
          congr 1
        | succ k =>
          have hklt : k < w.support.tail.length := by
            rw [hwsupp', List.length_map, List.length_range]; omega
          have h1 : w.getVert (k + 1) = w.support.tail[k]'hklt := by
            have hge := SimpleGraph.Walk.getVert_eq_support_getElem w (by omega : k + 1 ≤ w.length)
            rw [hge]
            cases w with
            | nil => simp at hwlen'; omega
            | cons _ _ => rfl
          rw [h1]
          simp only [hwsupp', List.getElem_map, List.getElem_range]
      have hlen_e : w.edges.length = c := by rw [SimpleGraph.Walk.length_edges, hwlen']
      have htrail : w.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def]
        refine List.nodup_iff_injective_getElem.mpr fun i j hij => ?_
        have hi : i.val < c := by omega
        have hj : j.val < c := by omega
        dsimp only at hij
        rw [SimpleGraph.Walk.getElem_edges i.isLt, SimpleGraph.Walk.getElem_edges j.isLt] at hij
        rw [hgetVert i.val (by omega), hgetVert (i.val + 1) (by omega),
          hgetVert j.val (by omega), hgetVert (j.val + 1) (by omega)] at hij
        ext
        rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv := congrArg Fin.val (hcyc_inj h1)
          dsimp only at hv
          rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
          exact hv
        · have hv1 := congrArg Fin.val (hcyc_inj h1)
          have hv2 := congrArg Fin.val (hcyc_inj h2)
          dsimp only at hv1 hv2
          rw [Nat.mod_eq_of_lt hi] at hv1
          rw [Nat.mod_eq_of_lt hj] at hv2
          have hz1 : (i.val : ZMod c) = (j.val : ZMod c) + 1 := by
            have := congrArg (fun n : ℕ => (n : ZMod c)) hv1
            simpa [ZMod.natCast_mod] using this
          have hz2 : (j.val : ZMod c) = (i.val : ZMod c) + 1 := by
            have := congrArg (fun n : ℕ => (n : ZMod c)) hv2.symm
            simpa [ZMod.natCast_mod] using this
          have h2eq : ((2 : ℕ) : ZMod c) = 0 := by
            have hadd : (i.val : ZMod c) = (i.val : ZMod c) + ((2 : ℕ) : ZMod c) := by
              have htmp : (i.val : ZMod c) = ((i.val : ZMod c) + 1) + 1 := by
                rw [← hz2]; exact hz1
              simpa [add_assoc, show (1 : ZMod c) + 1 = ((2 : ℕ) : ZMod c) by norm_num] using htmp
            have hsub := congrArg (fun x => x - (i.val : ZMod c)) hadd
            simpa using hsub.symm
          have hdvd := (ZMod.natCast_eq_zero_iff 2 c).mp h2eq
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
      have hne : w ≠ SimpleGraph.Walk.nil := by
        intro hnil; rw [hnil] at hwlen'; simp at hwlen'; omega
      have hcyc : w.IsCycle := (SimpleGraph.Walk.isCycle_def w).mpr ⟨htrail, hne, hnodup_supp⟩
      exact iInf_le_of_le (cyc ⟨0, by omega⟩)
        (iInf_le_of_le w (iInf_le_of_le hcyc (by rw [hwlen'])))
    · -- Lower bound: every cycle has length >= c
      refine le_iInf fun a => le_iInf fun w => le_iInf fun hw => ?_
      refine Nat.cast_le.mpr ?_
      have hlen3 : 3 ≤ w.length := walk_isCycle_three_le_length hw
      -- Step 1: every vertex in w.support has rank 0
      have hall0 : ∀ x ∈ w.support, rank x = 0 := by
        have hne_s : w.support.toFinset.Nonempty :=
          ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support w)⟩
        obtain ⟨xm, hxm_mem, hxm_max⟩ := Finset.exists_max_image w.support.toFinset rank hne_s
        have hxm_supp : xm ∈ w.support := List.mem_toFinset.mp hxm_mem
        have hmax0 : rank xm = 0 := by
          by_contra hpos
          have hrpos : 0 < rank xm := Nat.pos_of_ne_zero hpos
          let w' := w.rotate xm hxm_supp
          have hw' : w'.IsCycle := hw.rotate hxm_supp
          have hlen' : w'.length = w.length := SimpleGraph.Walk.length_rotate w xm hxm_supp
          have h3' : 3 ≤ w'.length := by omega
          have hadj1 : G.Adj xm (w'.getVert 1) := by
            have := w'.adj_getVert_succ (i := 0) (by omega)
            rwa [SimpleGraph.Walk.getVert_zero] at this
          have hadj2 : G.Adj xm (w'.getVert (w'.length - 1)) := by
            have := w'.adj_getVert_succ (i := w'.length - 1) (by omega)
            rw [show w'.length - 1 + 1 = w'.length by omega, SimpleGraph.Walk.getVert_length] at this
            exact this.symm
          have hle1 : rank (w'.getVert 1) ≤ rank xm := by
            apply hxm_max
            rw [List.mem_toFinset, ← SimpleGraph.Walk.mem_support_rotate_iff w xm hxm_supp]
            exact SimpleGraph.Walk.getVert_mem_support w' 1
          have hle2 : rank (w'.getVert (w'.length - 1)) ≤ rank xm := by
            apply hxm_max
            rw [List.mem_toFinset, ← SimpleGraph.Walk.mem_support_rotate_iff w xm hxm_supp]
            exact SimpleGraph.Walk.getVert_mem_support w' (w'.length - 1)
          have heq1 := hpeel xm (w'.getVert 1) hrpos hadj1 hle1
          have heq2 := hpeel xm (w'.getVert (w'.length - 1)) hrpos hadj2 hle2
          exact walk_isCycle_first_ne_last hw' (heq1.trans heq2.symm)
        intro x hx
        have hle := hxm_max x (List.mem_toFinset.mpr hx)
        omega
      -- Step 2: every w.getVert k is cyc (idx k)
      have hex : ∀ k : ℕ, ∃ i : Fin c, w.getVert k = cyc i := fun k =>
        (hrank0 _).mp (hall0 _ (SimpleGraph.Walk.getVert_mem_support w k))
      choose idx hidx using hex
      -- Step 3: consecutive indices differ by ±1 in ZMod c
      have hstep : ∀ k < w.length,
          ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) + 1 ∨
          ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) - 1 := by
        intro k hk
        have hadj := w.adj_getVert_succ hk
        rw [hidx k, hidx (k + 1)] at hadj
        exact hcyc_only (idx k) (idx (k + 1)) hadj
      have hne_two : ∀ k, k + 1 < w.length →
          ((idx (k + 2)).val : ZMod c) ≠ ((idx k).val : ZMod c) := by
        intro k hk heq
        have hfin : idx (k + 2) = idx k := by
          ext
          have h1 := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (idx (k + 2)).isLt,
               ZMod.val_natCast_of_lt (idx k).isLt] at h1
        have hveq : w.getVert k = w.getVert (k + 2) := by
          rw [hidx k, hidx (k + 2), hfin]
        exact walk_isCycle_getVert_ne_add_two hw hk hveq
      -- Step 4: constant direction along the whole walk
      have hdir : (∀ k < w.length, ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) + 1) ∨
          (∀ k < w.length, ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) - 1) := by
        rcases hstep 0 (by omega) with hplus | hminus
        · left
          intro k
          induction k with
          | zero => intro _; exact hplus
          | succ m ih =>
            intro hm
            have ihm := ih (by omega)
            rcases hstep (m + 1) hm with h1 | h2
            · exact h1
            · exfalso
              apply hne_two m (by omega)
              rw [h2, ihm]; ring
        · right
          intro k
          induction k with
          | zero => intro _; exact hminus
          | succ m ih =>
            intro hm
            have ihm := ih (by omega)
            rcases hstep (m + 1) hm with h1 | h2
            · exfalso
              apply hne_two m (by omega)
              rw [h1, ihm]; ring
            · exact h2
      have hzero : (w.length : ZMod c) = 0 := by
        have hend : idx w.length = idx 0 := by
          apply hcyc_inj
          rw [← hidx w.length, ← hidx 0, SimpleGraph.Walk.getVert_length,
            SimpleGraph.Walk.getVert_zero]
        rcases hdir with hplus | hminus
        · have hsum : ∀ k ≤ w.length,
              ((idx k).val : ZMod c) = ((idx 0).val : ZMod c) + (k : ZMod c) := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ m ih =>
              intro hm
              rw [hplus m (by omega), ih (by omega), Nat.cast_succ]; ring
          have h := hsum w.length le_rfl
          rw [hend] at h
          have h2 := congrArg (fun x => x - ((idx 0).val : ZMod c)) h
          simpa using h2.symm
        · have hsum : ∀ k ≤ w.length,
              ((idx k).val : ZMod c) = ((idx 0).val : ZMod c) - (k : ZMod c) := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ m ih =>
              intro hm
              rw [hminus m (by omega), ih (by omega), Nat.cast_succ]; ring
          have h := hsum w.length le_rfl
          rw [hend] at h
          have h2 := congrArg (fun x => ((idx 0).val : ZMod c) - x) h
          simpa using h2.symm
      have hdvd : c ∣ w.length := (ZMod.natCast_eq_zero_iff w.length c).mp hzero
      exact Nat.le_of_dvd (by omega) hdvd
  rw [SimpleGraph.girth, hegirth]
  simp

/-! ## Section 3: The Girth c = 3 Pair (n = 6) -/

def S_FG3 : Set (Sym2 (Fin 6)) := {s(0, 3), s(1, 4), s(2, 5)}
def S_FH3 : Set (Sym2 (Fin 6)) := {s(2, 5), s(2, 4), s(4, 3)}

def S_G3 : Set (Sym2 (Fin 6)) :=
  insert s(0, 2) (insert s(1, 2) (insert s(0, 1) S_FG3))

def S_H3 : Set (Sym2 (Fin 6)) :=
  insert s(0, 2) (insert s(1, 2) (insert s(0, 1) S_FH3))

def G3 : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet S_G3
def H3 : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet S_H3

lemma mem_S_G3_iff (x y : Fin 6) :
    G3.Adj x y ↔ (s(x, y) ∈ S_G3 ∧ x ≠ y) := SimpleGraph.fromEdgeSet_adj S_G3

lemma mem_S_H3_iff (x y : Fin 6) :
    H3.Adj x y ↔ (s(x, y) ∈ S_H3 ∧ x ≠ y) := SimpleGraph.fromEdgeSet_adj S_H3

lemma G3_connected : G3.Connected := by
  have h01 : G3.Adj 0 1 := by simp [G3, S_G3, S_FG3]
  have h02 : G3.Adj 0 2 := by simp [G3, S_G3, S_FG3]
  have h03 : G3.Adj 0 3 := by simp [G3, S_G3, S_FG3]
  have h14 : G3.Adj 1 4 := by simp [G3, S_G3, S_FG3]
  have h25 : G3.Adj 2 5 := by simp [G3, S_G3, S_FG3]
  have hreach : ∀ x : Fin 6, G3.Reachable 0 x := by
    intro x; fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
    · exact h01.reachable.trans h14.reachable
    · exact h02.reachable.trans h25.reachable
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

lemma H3_connected : H3.Connected := by
  have h01 : H3.Adj 0 1 := by simp [H3, S_H3, S_FH3]
  have h02 : H3.Adj 0 2 := by simp [H3, S_H3, S_FH3]
  have h25 : H3.Adj 2 5 := by simp [H3, S_H3, S_FH3]
  have h24 : H3.Adj 2 4 := by simp [H3, S_H3, S_FH3]
  have h43 : H3.Adj 4 3 := by simp [H3, S_H3, S_FH3]
  have hreach : ∀ x : Fin 6, H3.Reachable 0 x := by
    intro x; fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h02.reachable.trans (h24.reachable.trans h43.reachable)
    · exact h02.reachable.trans h24.reachable
    · exact h02.reachable.trans h25.reachable
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

lemma G3_edgeSet_ncard : G3.edgeSet.ncard = Fintype.card (Fin 6) := by
  let f : Fin 6 → Sym2 (Fin 6) := ![s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 4), s(2, 5)]
  have hrange : G3.edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro ⟨hmem, _⟩
        rcases hmem with h | h | h | h | h | h
        · exact ⟨2, by simpa [f] using h.symm⟩
        · exact ⟨1, by simpa [f] using h.symm⟩
        · exact ⟨0, by simpa [f] using h.symm⟩
        · exact ⟨3, by simpa [f] using h.symm⟩
        · exact ⟨4, by simpa [f] using h.symm⟩
        · exact ⟨5, by simpa [f] using h.symm⟩
      · rintro ⟨i, hi⟩
        fin_cases i <;>
        · dsimp [f] at hi
          rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

lemma H3_edgeSet_ncard : H3.edgeSet.ncard = Fintype.card (Fin 6) := by
  let f : Fin 6 → Sym2 (Fin 6) := ![s(0, 1), s(1, 2), s(0, 2), s(2, 5), s(2, 4), s(4, 3)]
  have hrange : H3.edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, H3, SimpleGraph.fromEdgeSet_adj, S_H3, S_FH3,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro ⟨hmem, _⟩
        rcases hmem with h | h | h | h | h | h
        · exact ⟨2, by simpa [f] using h.symm⟩
        · exact ⟨1, by simpa [f] using h.symm⟩
        · exact ⟨0, by simpa [f] using h.symm⟩
        · exact ⟨3, by simpa [f] using h.symm⟩
        · exact ⟨4, by simpa [f] using h.symm⟩
        · exact ⟨5, by simpa [f] using h.symm⟩
      · rintro ⟨i, hi⟩
        fin_cases i <;>
        · dsimp [f] at hi
          rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

lemma G3_girth : G3.girth = 3 := by
  refine girth_eq_of_peeling G3 (c := 3) (by omega)
    (cyc := fun i : Fin 3 => ⟨i.val, by omega⟩)
    (hcyc_inj := fun i j h => by
      have hv : i.val = j.val := congrArg (Fin.val : Fin 6 → ℕ) h
      exact Fin.ext hv)
    (hcyc_adj := fun i => by fin_cases i <;> simp [G3, S_G3, S_FG3])
    (rank := fun x => if x.val < 3 then 0 else 1)
    (parent := fun x => match x.val with | 3 => 0 | 4 => 1 | 5 => 2 | _ => 0)
    (hrank0 := fun x => by
      fin_cases x
      · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => rfl⟩
      · simp; intro i; fin_cases i <;> decide
      · simp; intro i; fin_cases i <;> decide
      · simp; intro i; fin_cases i <;> decide)
    (hpeel := fun x y hr hadj hle => by
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      fin_cases x <;> fin_cases y <;> simp at hr hadj hle ⊢)
    (hcyc_only := fun i j hadj => by
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      fin_cases i <;> fin_cases j <;> simp at hadj <;> decide)

lemma H3_girth : H3.girth = 3 := by
  refine girth_eq_of_peeling H3 (c := 3) (by omega)
    (cyc := fun i : Fin 3 => ⟨i.val, by omega⟩)
    (hcyc_inj := fun i j h => by
      have hv : i.val = j.val := congrArg (Fin.val : Fin 6 → ℕ) h
      exact Fin.ext hv)
    (hcyc_adj := fun i => by fin_cases i <;> simp [H3, S_H3, S_FH3])
    (rank := fun x => match x.val with | 0 => 0 | 1 => 0 | 2 => 0 | 4 => 1 | 5 => 1 | _ => 2)
    (parent := fun x => match x.val with | 4 => 2 | 5 => 2 | 3 => 4 | _ => 0)
    (hrank0 := fun x => by
      fin_cases x
      · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => rfl⟩
      · simp; intro i; fin_cases i <;> decide
      · simp; intro i; fin_cases i <;> decide
      · simp; intro i; fin_cases i <;> decide)
    (hpeel := fun x y hr hadj hle => by
      simp only [H3, SimpleGraph.fromEdgeSet_adj, S_H3, S_FH3,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      fin_cases x <;> fin_cases y <;> simp at hr hadj hle ⊢)
    (hcyc_only := fun i j hadj => by
      simp only [H3, SimpleGraph.fromEdgeSet_adj, S_H3, S_FH3,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      fin_cases i <;> fin_cases j <;> simp at hadj <;> decide)

lemma G3_not_iso_H3 : ¬ Nonempty (G3 ≃g H3) := by
  rintro ⟨φ⟩
  let x := φ.symm 2
  let a := φ.symm 0
  let b := φ.symm 1
  let d := φ.symm 4
  let e := φ.symm 5
  have ha : G3.Adj x a := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
  have hb : G3.Adj x b := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
  have hd : G3.Adj x d := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
  have he : G3.Adj x e := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
  have hab : a ≠ b := fun h => absurd (φ.symm.injective h) (by decide)
  have had : a ≠ d := fun h => absurd (φ.symm.injective h) (by decide)
  have hae : a ≠ e := fun h => absurd (φ.symm.injective h) (by decide)
  have hbd : b ≠ d := fun h => absurd (φ.symm.injective h) (by decide)
  have hbe : b ≠ e := fun h => absurd (φ.symm.injective h) (by decide)
  have hde : d ≠ e := fun h => absurd (φ.symm.injective h) (by decide)
  have hdeg3 : ∀ v : Fin 6, ∃ p q r : Fin 6, ∀ t : Fin 6, G3.Adj v t → t = p ∨ t = q ∨ t = r := by
    intro v
    fin_cases v
    · refine ⟨1, 2, 3, fun t ht => ?_⟩
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at ht
      fin_cases t <;> simp at ht ⊢
    · refine ⟨0, 2, 4, fun t ht => ?_⟩
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at ht
      fin_cases t <;> simp at ht ⊢
    · refine ⟨0, 1, 5, fun t ht => ?_⟩
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at ht
      fin_cases t <;> simp at ht ⊢
    · refine ⟨0, 0, 0, fun t ht => ?_⟩
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at ht
      fin_cases t <;> simp at ht ⊢
    · refine ⟨1, 1, 1, fun t ht => ?_⟩
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at ht
      fin_cases t <;> simp at ht ⊢
    · refine ⟨2, 2, 2, fun t ht => ?_⟩
      simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at ht
      fin_cases t <;> simp at ht ⊢
  obtain ⟨p, q, r, hnbr⟩ := hdeg3 x
  rcases hnbr a ha with rfl | rfl | rfl <;>
  rcases hnbr b hb with h1 | h1 | h1 <;>
  rcases hnbr d hd with h2 | h2 | h2 <;>
  rcases hnbr e he with h3 | h3 | h3 <;>
  simp_all

lemma G3_chrom_eq_H3 (q : ℕ) : chrom q G3 = chrom q H3 := by
  have eq1 : chrom q G3 + chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FG3)) =
      chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(0, 1) S_FG3))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(1, 2) S_FG3))) :=
    chrom_triangle_del_edgeSet q S_FG3 (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide)
  have eq2 : chrom q H3 + chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FH3)) =
      chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(0, 1) S_FH3))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(1, 2) S_FH3))) :=
    chrom_triangle_del_edgeSet q S_FH3 (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide)
  have eq3 : chrom q (SimpleGraph.fromEdgeSet (insert s((2 : Fin 6), 0) (insert s(1, 2) S_FH3))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s((1 : Fin 6), 0) S_FH3)) =
      chrom q (SimpleGraph.fromEdgeSet (insert s((2 : Fin 6), 0) (insert s(1, 0) S_FH3))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s((1 : Fin 6), 2) S_FH3)) :=
    chrom_slide_edgeSet q S_FH3 (u := 1) (v := 2) (w := 0) (by decide) (by decide) (by decide)
  -- Normalize swapped Sym2 pairs in eq3
  have hs02 : s((2 : Fin 6), 0) = s(0, 2) := Sym2.eq_swap
  have hs01 : s((1 : Fin 6), 0) = s(0, 1) := Sym2.eq_swap
  rw [hs02, hs01] at eq3
  -- 4 explicit Fin 6 isomorphisms
  have iso1 : SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(0, 1) S_FG3)) ≃g
      SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(0, 1) S_FH3)) := by
    let e : Fin 6 ≃ Fin 6 :=
      { toFun := ![2, 4, 0, 5, 3, 1]
        invFun := ![2, 5, 0, 4, 1, 3]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine isoOfSym2 _ _ e ?_ ?_
    · intro p hp
      simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
    · intro p hp
      simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
  have iso2 : SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(1, 2) S_FG3)) ≃g
      SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(0, 1) S_FH3)) := by
    let e : Fin 6 ≃ Fin 6 :=
      { toFun := ![4, 0, 2, 3, 1, 5]
        invFun := ![1, 4, 2, 3, 0, 5]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine isoOfSym2 _ _ e ?_ ?_
    · intro p hp
      simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
    · intro p hp
      simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
  have iso3 : SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 1) S_FH3) ≃g
      SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FG3) := by
    let e : Fin 6 ≃ Fin 6 :=
      { toFun := ![1, 4, 0, 5, 2, 3]
        invFun := ![2, 0, 4, 5, 1, 3]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine isoOfSym2 _ _ e ?_ ?_
    · intro p hp
      simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
    · intro p hp
      simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
  have iso4 : SimpleGraph.fromEdgeSet (insert s((1 : Fin 6), 2) S_FH3) ≃g
      SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FH3) := by
    let e : Fin 6 ≃ Fin 6 :=
      { toFun := ![1, 0, 2, 3, 4, 5]
        invFun := ![1, 0, 2, 3, 4, 5]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine isoOfSym2 _ _ e ?_ ?_
    · intro p hp
      simp only [S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
    · intro p hp
      simp only [S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [e, Sym2.map_mk]
  rw [chrom_congr iso1 q, chrom_congr iso2 q] at eq1
  rw [chrom_congr iso3 q, chrom_congr iso4 q] at eq3
  -- Combine eq1, eq2, eq3 additively
  set a := chrom q G3
  set b := chrom q H3
  set x1 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FG3))
  set x2 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FH3))
  set y1 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(0, 1) S_FH3)))
  set y2 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(1, 2) S_FH3)))
  -- eq1: a + x1 = y1 + y1
  -- eq2: b + x2 = y1 + y2
  -- eq3: y2 + x1 = y1 + x2
  have hsum : a + (x1 + y1 + y2 + x2) = b + (x1 + y1 + y2 + x2) := by
    calc a + (x1 + y1 + y2 + x2)
        = (a + x1) + (y1 + x2) + y2 := by abel
      _ = (y1 + y1) + (y2 + x1) + y2 := by rw [eq1, ← eq3]
      _ = (y1 + y2) + (y1 + x1 + y2) := by abel
      _ = (b + x2) + (y1 + x1 + y2) := by rw [← eq2]
      _ = b + (x1 + y1 + y2 + x2) := by abel
  exact mvpoly_add_right_cancel hsum

lemma case_girth_three :
    ∃ (n : ℕ) (G H : SimpleGraph (Fin n)),
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth G 3 ∧
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth H 3 ∧
      ¬ Nonempty (G ≃g H) ∧
      ∀ q : ℕ, OMA.S_arxiv_2607_09563.chromaticTruncation q G =
        OMA.S_arxiv_2607_09563.chromaticTruncation q H :=
  ⟨6, G3, H3,
    ⟨G3_connected, by simpa using G3_edgeSet_ncard, G3_girth⟩,
    ⟨H3_connected, by simpa using H3_edgeSet_ncard, H3_girth⟩,
    G3_not_iso_H3,
    fun q => G3_chrom_eq_H3 q⟩

/-! ## Section 4: The Arbitrary Girth c >= 4 Family -/

inductive V (c : ℕ) : Type
  | cyc (i : Fin c)
  | leaf (k : Fin (c - 2))
  | pMid
  | pLeaf
  | comb (j : Fin (c - 2))
  | combLeaf (j : Fin (c - 2))
  deriving DecidableEq

def VEquiv (c : ℕ) :
    V c ≃ Fin c ⊕ Fin (c - 2) ⊕ Bool ⊕ Fin (c - 2) ⊕ Fin (c - 2) where
  toFun
    | .cyc i => Sum.inl i
    | .leaf k => Sum.inr (Sum.inl k)
    | .pMid => Sum.inr (Sum.inr (Sum.inl false))
    | .pLeaf => Sum.inr (Sum.inr (Sum.inl true))
    | .comb j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .combLeaf j => Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))
  invFun
    | Sum.inl i => .cyc i
    | Sum.inr (Sum.inl k) => .leaf k
    | Sum.inr (Sum.inr (Sum.inl false)) => .pMid
    | Sum.inr (Sum.inr (Sum.inl true)) => .pLeaf
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .comb j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => .combLeaf j
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | k | b | j | j
    · rfl
    · rfl
    · cases b <;> rfl
    · rfl
    · rfl

instance (c : ℕ) : Fintype (V c) := Fintype.ofEquiv _ (VEquiv c).symm

-- Distinguished vertices for c >= 4
def v0 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨0, by omega⟩
def v1 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨1, by omega⟩
def vcm2 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨c - 2, by omega⟩
def vcm1 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨c - 1, by omega⟩
def a0 {c : ℕ} (hc : 4 ≤ c) : V c := .leaf ⟨0, by omega⟩
def acm3 {c : ℕ} (hc : 4 ≤ c) : V c := .leaf ⟨c - 3, by omega⟩
def w0 {c : ℕ} (hc : 4 ≤ c) : V c := .comb ⟨0, by omega⟩

-- Edge sets for Gc and Hc
def E_cyc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ i : Fin c, e = s(.cyc i, .cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) }

def E_comb (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  {s(vcm1 hc, w0 hc)} ∪
  { e | ∃ (j : ℕ) (hj : j + 1 < c - 2), e = s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩) } ∪
  { e | ∃ j : Fin (c - 2), e = s(.comb j, .combLeaf j) }

def E_leavesG (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ k : Fin (c - 2), e = s(.cyc ⟨k.val + 1, by omega⟩, .leaf k) }

def E_leavesH (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ k : Fin (c - 2), e = s(.cyc ⟨k.val + 2, by omega⟩, .leaf k) }

def S_Gc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_cyc c hc ∪ E_comb c hc ∪ E_leavesG c hc ∪ {s(vcm2 hc, .pMid), s(.pMid, .pLeaf)}

def S_Hc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_cyc c hc ∪ E_comb c hc ∪ E_leavesH c hc ∪ {s(v1 hc, .pMid), s(.pMid, .pLeaf)}

def Gc (c : ℕ) (hc : 4 ≤ c) : SimpleGraph (V c) := SimpleGraph.fromEdgeSet (S_Gc c hc)
def Hc (c : ℕ) (hc : 4 ≤ c) : SimpleGraph (V c) := SimpleGraph.fromEdgeSet (S_Hc c hc)

lemma Gc_adj_iff {c : ℕ} (hc : 4 ≤ c) (x y : V c) :
    (Gc c hc).Adj x y ↔ s(x, y) ∈ S_Gc c hc ∧ x ≠ y := SimpleGraph.fromEdgeSet_adj _

lemma Hc_adj_iff {c : ℕ} (hc : 4 ≤ c) (x y : V c) :
    (Hc c hc).Adj x y ↔ s(x, y) ∈ S_Hc c hc ∧ x ≠ y := SimpleGraph.fromEdgeSet_adj _

lemma mem_S_Gc_of_cyc {c : ℕ} (hc : 4 ≤ c) (i : Fin c) :
    (Gc c hc).Adj (.cyc i) (.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
  rw [Gc_adj_iff]
  refine ⟨Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), ?_⟩
  intro h
  have hv : i.val = (i.val + 1) % c := congrArg Fin.val (V.cyc.inj h)
  have hi := i.isLt
  by_cases hlast : i.val + 1 = c
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma mem_S_Hc_of_cyc {c : ℕ} (hc : 4 ≤ c) (i : Fin c) :
    (Hc c hc).Adj (.cyc i) (.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
  rw [Hc_adj_iff]
  refine ⟨Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), ?_⟩
  intro h
  have hv : i.val = (i.val + 1) % c := congrArg Fin.val (V.cyc.inj h)
  have hi := i.isLt
  by_cases hlast : i.val + 1 = c
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma Gc_connected {c : ℕ} (hc : 4 ≤ c) : (Gc c hc).Connected := by
  have hcyc_reach : ∀ (m : ℕ) (hm : m < c), (Gc c hc).Reachable (v0 hc) (.cyc ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hadj := mem_S_Gc_of_cyc hc ⟨k, by omega⟩
      have hmod : (k + 1) % c = k + 1 := Nat.mod_eq_of_lt hk
      have hadj' : (Gc c hc).Adj (.cyc ⟨k, by omega⟩) (.cyc ⟨k + 1, hk⟩) := by
        simpa [hmod] using hadj
      exact h1.trans hadj'.reachable
  have hcomb_reach : ∀ (j : ℕ) (hj : j < c - 2), (Gc c hc).Reachable (v0 hc) (.comb ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hcyc_reach (c - 1) (by omega)
      have hadj : (Gc c hc).Adj (vcm1 hc) (w0 hc) := by
        rw [Gc_adj_iff]
        exact ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inl rfl)))), by simp [vcm1, w0]⟩
      exact h1.trans hadj.reachable
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have hadj : (Gc c hc).Adj (.comb ⟨r, by omega⟩) (.comb ⟨r + 1, hr⟩) := by
        rw [Gc_adj_iff]
        refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, hr, rfl⟩)))), ?_⟩
        intro h; have hv := congrArg Fin.val (V.comb.inj h); dsimp at hv; omega
      exact h1.trans hadj.reachable
  have hreach : ∀ x : V c, (Gc c hc).Reachable (v0 hc) x := by
    intro x
    cases x with
    | cyc i => exact hcyc_reach i.val i.isLt
    | leaf k =>
      have h1 := hcyc_reach (k.val + 1) (by omega)
      have hadj : (Gc c hc).Adj (.cyc ⟨k.val + 1, by omega⟩) (.leaf k) := by
        rw [Gc_adj_iff]
        exact ⟨Or.inl (Or.inr ⟨k, rfl⟩), by simp⟩
      exact h1.trans hadj.reachable
    | pMid =>
      have h1 := hcyc_reach (c - 2) (by omega)
      have hadj : (Gc c hc).Adj (vcm2 hc) .pMid := by
        rw [Gc_adj_iff]
        exact ⟨Or.inr (Or.inl rfl), by simp [vcm2]⟩
      exact h1.trans hadj.reachable
    | pLeaf =>
      have h1 := hcyc_reach (c - 2) (by omega)
      have hadj1 : (Gc c hc).Adj (vcm2 hc) .pMid := by
        rw [Gc_adj_iff]
        exact ⟨Or.inr (Or.inl rfl), by simp [vcm2]⟩
      have hadj2 : (Gc c hc).Adj .pMid .pLeaf := by
        rw [Gc_adj_iff]
        exact ⟨Or.inr (Or.inr rfl), by simp⟩
      exact (h1.trans hadj1.reachable).trans hadj2.reachable
    | comb j => exact hcomb_reach j.val j.isLt
    | combLeaf j =>
      have h1 := hcomb_reach j.val j.isLt
      have hadj : (Gc c hc).Adj (.comb j) (.combLeaf j) := by
        rw [Gc_adj_iff]
        exact ⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨j, rfl⟩))), by simp⟩
      exact h1.trans hadj.reachable
  have : Nonempty (V c) := ⟨v0 hc⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

lemma Hc_connected {c : ℕ} (hc : 4 ≤ c) : (Hc c hc).Connected := by
  have hcyc_reach : ∀ (m : ℕ) (hm : m < c), (Hc c hc).Reachable (v0 hc) (.cyc ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hadj := mem_S_Hc_of_cyc hc ⟨k, by omega⟩
      have hmod : (k + 1) % c = k + 1 := Nat.mod_eq_of_lt hk
      have hadj' : (Hc c hc).Adj (.cyc ⟨k, by omega⟩) (.cyc ⟨k + 1, hk⟩) := by
        simpa [hmod] using hadj
      exact h1.trans hadj'.reachable
  have hcomb_reach : ∀ (j : ℕ) (hj : j < c - 2), (Hc c hc).Reachable (v0 hc) (.comb ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hcyc_reach (c - 1) (by omega)
      have hadj : (Hc c hc).Adj (vcm1 hc) (w0 hc) := by
        rw [Hc_adj_iff]
        exact ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inl rfl)))), by simp [vcm1, w0]⟩
      exact h1.trans hadj.reachable
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have hadj : (Hc c hc).Adj (.comb ⟨r, by omega⟩) (.comb ⟨r + 1, hr⟩) := by
        rw [Hc_adj_iff]
        refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, hr, rfl⟩)))), ?_⟩
        intro h; have hv := congrArg Fin.val (V.comb.inj h); dsimp at hv; omega
      exact h1.trans hadj.reachable
  have hreach : ∀ x : V c, (Hc c hc).Reachable (v0 hc) x := by
    intro x
    cases x with
    | cyc i => exact hcyc_reach i.val i.isLt
    | leaf k =>
      have h1 := hcyc_reach (k.val + 2) (by omega)
      have hadj : (Hc c hc).Adj (.cyc ⟨k.val + 2, by omega⟩) (.leaf k) := by
        rw [Hc_adj_iff]
        exact ⟨Or.inl (Or.inr ⟨k, rfl⟩), by simp⟩
      exact h1.trans hadj.reachable
    | pMid =>
      have h1 := hcyc_reach 1 (by omega)
      have hadj : (Hc c hc).Adj (v1 hc) .pMid := by
        rw [Hc_adj_iff]
        exact ⟨Or.inr (Or.inl rfl), by simp [v1]⟩
      exact h1.trans hadj.reachable
    | pLeaf =>
      have h1 := hcyc_reach 1 (by omega)
      have hadj1 : (Hc c hc).Adj (v1 hc) .pMid := by
        rw [Hc_adj_iff]
        exact ⟨Or.inr (Or.inl rfl), by simp [v1]⟩
      have hadj2 : (Hc c hc).Adj .pMid .pLeaf := by
        rw [Hc_adj_iff]
        exact ⟨Or.inr (Or.inr rfl), by simp⟩
      exact (h1.trans hadj1.reachable).trans hadj2.reachable
    | comb j => exact hcomb_reach j.val j.isLt
    | combLeaf j =>
      have h1 := hcomb_reach j.val j.isLt
      have hadj : (Hc c hc).Adj (.comb j) (.combLeaf j) := by
        rw [Hc_adj_iff]
        exact ⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨j, rfl⟩))), by simp⟩
      exact h1.trans hadj.reachable
  have : Nonempty (V c) := ⟨v0 hc⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

lemma cyc_step_inj {c : ℕ} (hc : 4 ≤ c) (i₁ i₂ : Fin c)
    (h : s((V.cyc i₁ : V c), .cyc ⟨(i₁.val + 1) % c, Nat.mod_lt _ (by omega)⟩) =
         s(.cyc i₂, .cyc ⟨(i₂.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) :
    i₁ = i₂ := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact V.cyc.inj h1
  · have hv1 : i₁.val = (i₂.val + 1) % c := congrArg Fin.val (V.cyc.inj h1)
    have hv2 : (i₁.val + 1) % c = i₂.val := congrArg Fin.val (V.cyc.inj h2)
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    by_cases ha : i₁.val + 1 = c <;> by_cases hb : i₂.val + 1 = c
    · rw [ha, Nat.mod_self] at hv2; rw [hb, Nat.mod_self] at hv1; omega
    · rw [ha, Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv2; rw [hb, Nat.mod_self] at hv1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv2; rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega

lemma Gc_edgeSet_ncard {c : ℕ} (hc : 4 ≤ c) :
    (Gc c hc).edgeSet.ncard = Fintype.card (V c) := by
  let f : V c → Sym2 (V c) := fun x => match x with
    | .cyc i => s(.cyc i, .cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)
    | .leaf k => s(.cyc ⟨k.val + 1, by omega⟩, .leaf k)
    | .pMid => s(vcm2 hc, .pMid)
    | .pLeaf => s(.pMid, .pLeaf)
    | .comb j => if hj : j.val = 0 then s(vcm1 hc, .comb j)
        else s(.comb ⟨j.val - 1, by omega⟩, .comb j)
    | .combLeaf j => s(.comb j, .combLeaf j)
  have hrange : (Gc c hc).edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Gc_adj_iff, S_Gc, E_cyc, E_comb, E_leavesG,
        Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro ⟨hmem, _⟩
        rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
        · exact ⟨.cyc i, hi.symm⟩
        · exact ⟨w0 hc, by simpa [f, w0] using h0.symm⟩
        · refine ⟨.comb ⟨j + 1, hj⟩, ?_⟩
          have hne : j + 1 ≠ 0 := by omega
          simpa [f, hne] using hjj.symm
        · exact ⟨.combLeaf j, hj.symm⟩
        · exact ⟨.leaf k, hk.symm⟩
        · exact ⟨.pMid, hp1.symm⟩
        · exact ⟨.pLeaf, hp2.symm⟩
      · rintro ⟨u, hu⟩
        cases u with
        | cyc i =>
          dsimp [f] at hu
          refine ⟨Or.inl (Or.inl (Or.inl ⟨i, hu.symm⟩)), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          · have h12 := h1.trans h2.symm
            have hv := congrArg Fin.val (V.cyc.inj h12)
            dsimp only at hv
            have hi := i.isLt
            by_cases hlast : i.val + 1 = c
            · rw [hlast, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        | leaf k =>
          dsimp [f] at hu
          refine ⟨Or.inl (Or.inr ⟨k, hu.symm⟩), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp)
        | pMid =>
          dsimp [f] at hu
          refine ⟨Or.inr (Or.inl hu.symm), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp [vcm2])
        | pLeaf =>
          dsimp [f] at hu
          refine ⟨Or.inr (Or.inr hu.symm), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp)
        | comb j =>
          dsimp [f] at hu
          split_ifs at hu with hj0
          · have hjw : V.comb j = w0 hc := congrArg V.comb (Fin.ext hj0)
            rw [hjw] at hu
            refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hu.symm)))), ?_⟩
            intro hxy; subst hxy
            rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp [vcm1, w0])
          · have hjs : j = ⟨(j.val - 1) + 1, by omega⟩ := by ext; dsimp; omega
            refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨j.val - 1, by omega, by rw [← hu]; congr 2⟩)))), ?_⟩
            intro hxy; subst hxy
            rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            · have hv := congrArg Fin.val (V.comb.inj (h1.trans h2.symm)); dsimp at hv; omega
        | combLeaf j =>
          dsimp [f] at hu
          refine ⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨j, hu.symm⟩))), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp)
  have hinj : Function.Injective f := by
    intro u₁ u₂ h
    cases u₁ with
    | cyc i₁ =>
      cases u₂ with
      | cyc i₂ => exact congrArg V.cyc (cyc_step_inj hc i₁ i₂ h)
      | comb j₂ =>
        dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, vcm2] at h
    | leaf k₁ =>
      cases u₂ with
      | leaf k₂ =>
        dsimp [f] at h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · simp at h1
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, vcm2] at h
    | pMid =>
      cases u₂ with
      | pMid => rfl
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1, vcm2] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, vcm2] at h
    | pLeaf =>
      cases u₂ with
      | pLeaf => rfl
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, vcm2] at h
    | comb j₁ =>
      cases u₂ with
      | comb j₂ =>
        dsimp [f] at h
        split_ifs at h with h1 h2 h2
        · exact congrArg V.comb (Fin.ext (by omega))
        · simp [Sym2.eq_iff, vcm1] at h
        · simp [Sym2.eq_iff, vcm1] at h
        · rcases Sym2.eq_iff.mp h with ⟨_, ha⟩ | ⟨ha, hb⟩
          · exact ha
          · have hv1 := congrArg Fin.val (V.comb.inj ha)
            have hv2 := congrArg Fin.val (V.comb.inj hb)
            dsimp at hv1 hv2; omega
      | _ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1, vcm2] at h
    | combLeaf j₁ =>
      cases u₂ with
      | combLeaf j₂ =>
        dsimp [f] at h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · simp at h1
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, vcm2] at h
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

lemma Hc_edgeSet_ncard {c : ℕ} (hc : 4 ≤ c) :
    (Hc c hc).edgeSet.ncard = Fintype.card (V c) := by
  let f : V c → Sym2 (V c) := fun x => match x with
    | .cyc i => s(.cyc i, .cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)
    | .leaf k => s(.cyc ⟨k.val + 2, by omega⟩, .leaf k)
    | .pMid => s(v1 hc, .pMid)
    | .pLeaf => s(.pMid, .pLeaf)
    | .comb j => if hj : j.val = 0 then s(vcm1 hc, .comb j)
        else s(.comb ⟨j.val - 1, by omega⟩, .comb j)
    | .combLeaf j => s(.comb j, .combLeaf j)
  have hrange : (Hc c hc).edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Hc_adj_iff, S_Hc, E_cyc, E_comb, E_leavesH,
        Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro ⟨hmem, _⟩
        rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
        · exact ⟨.cyc i, hi.symm⟩
        · exact ⟨w0 hc, by simpa [f, w0] using h0.symm⟩
        · refine ⟨.comb ⟨j + 1, hj⟩, ?_⟩
          have hne : j + 1 ≠ 0 := by omega
          simpa [f, hne] using hjj.symm
        · exact ⟨.combLeaf j, hj.symm⟩
        · exact ⟨.leaf k, hk.symm⟩
        · exact ⟨.pMid, hp1.symm⟩
        · exact ⟨.pLeaf, hp2.symm⟩
      · rintro ⟨u, hu⟩
        cases u with
        | cyc i =>
          dsimp [f] at hu
          refine ⟨Or.inl (Or.inl (Or.inl ⟨i, hu.symm⟩)), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          · have hv := congrArg Fin.val (V.cyc.inj (h1.trans h2.symm))
            dsimp only at hv
            have hi := i.isLt
            by_cases hlast : i.val + 1 = c
            · rw [hlast, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        | leaf k =>
          dsimp [f] at hu
          refine ⟨Or.inl (Or.inr ⟨k, hu.symm⟩), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp)
        | pMid =>
          dsimp [f] at hu
          refine ⟨Or.inr (Or.inl hu.symm), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp [v1])
        | pLeaf =>
          dsimp [f] at hu
          refine ⟨Or.inr (Or.inr hu.symm), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp)
        | comb j =>
          dsimp [f] at hu
          split_ifs at hu with hj0
          · have hjw : V.comb j = w0 hc := congrArg V.comb (Fin.ext hj0)
            rw [hjw] at hu
            refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hu.symm)))), ?_⟩
            intro hxy; subst hxy
            rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp [vcm1, w0])
          · have hjs : j = ⟨(j.val - 1) + 1, by omega⟩ := by ext; dsimp; omega
            refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨j.val - 1, by omega, by rw [← hu]; congr 2⟩)))), ?_⟩
            intro hxy; subst hxy
            rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            · have hv := congrArg Fin.val (V.comb.inj (h1.trans h2.symm)); dsimp at hv; omega
        | combLeaf j =>
          dsimp [f] at hu
          refine ⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨j, hu.symm⟩))), ?_⟩
          intro hxy; subst hxy
          rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by simp)
  have hinj : Function.Injective f := by
    intro u₁ u₂ h
    cases u₁ with
    | cyc i₁ =>
      cases u₂ with
      | cyc i₂ => exact congrArg V.cyc (cyc_step_inj hc i₁ i₂ h)
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, v1] at h
    | leaf k₁ =>
      cases u₂ with
      | leaf k₂ =>
        dsimp [f] at h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · simp at h1
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, v1] at h
    | pMid =>
      cases u₂ with
      | pMid => rfl
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1, v1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, v1] at h
    | pLeaf =>
      cases u₂ with
      | pLeaf => rfl
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, v1] at h
    | comb j₁ =>
      cases u₂ with
      | comb j₂ =>
        dsimp [f] at h
        split_ifs at h with h1 h2 h2
        · exact congrArg V.comb (Fin.ext (by omega))
        · simp [Sym2.eq_iff, vcm1] at h
        · simp [Sym2.eq_iff, vcm1] at h
        · rcases Sym2.eq_iff.mp h with ⟨_, ha⟩ | ⟨ha, hb⟩
          · exact ha
          · have hv1 := congrArg Fin.val (V.comb.inj ha)
            have hv2 := congrArg Fin.val (V.comb.inj hb)
            dsimp at hv1 hv2; omega
      | _ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1, v1] at h
    | combLeaf j₁ =>
      cases u₂ with
      | combLeaf j₂ =>
        dsimp [f] at h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · simp at h1
      | comb j₂ => dsimp [f] at h; split_ifs at h <;> simp [Sym2.eq_iff, vcm1] at h
      | _ => dsimp [f] at h; simp [Sym2.eq_iff, v1] at h
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

def rankV {c : ℕ} : V c → ℕ
  | .cyc _ => 0
  | .leaf _ => 1
  | .pMid => 1
  | .pLeaf => 2
  | .comb j => j.val + 1
  | .combLeaf j => j.val + 2

lemma cyc_only_of_E_cyc {c : ℕ} (hc : 4 ≤ c) (i j : Fin c)
    (h : s((V.cyc i : V c), .cyc j) ∈ E_cyc c hc) :
    (j.val : ZMod c) = (i.val : ZMod c) + 1 ∨ (j.val : ZMod c) = (i.val : ZMod c) - 1 := by
  have : NeZero c := ⟨by omega⟩
  rcases h with ⟨k, hk⟩
  rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hv1 : i.val = k.val := congrArg Fin.val (V.cyc.inj h1)
    have hv2 : j.val = (k.val + 1) % c := congrArg Fin.val (V.cyc.inj h2)
    have hz := congrArg (fun n : ℕ => (n : ZMod c)) hv2
    simpa [hv1, ZMod.natCast_mod] using hz
  · right
    have hv1 : i.val = (k.val + 1) % c := congrArg Fin.val (V.cyc.inj h1)
    have hv2 : j.val = k.val := congrArg Fin.val (V.cyc.inj h2)
    have hz := congrArg (fun n : ℕ => (n : ZMod c)) hv1
    have hz' : (i.val : ZMod c) = (j.val : ZMod c) + 1 := by
      simpa [hv2, ZMod.natCast_mod] using hz
    rw [hz']; ring

lemma Gc_girth {c : ℕ} (hc : 4 ≤ c) : (Gc c hc).girth = c := by
  let parentG : V c → V c := fun x => match x with
    | .cyc _ => v0 hc
    | .leaf k => .cyc ⟨k.val + 1, by omega⟩
    | .pMid => vcm2 hc
    | .pLeaf => .pMid
    | .comb j => if j.val = 0 then vcm1 hc else .comb ⟨j.val - 1, by omega⟩
    | .combLeaf j => .comb j
  refine girth_eq_of_peeling (Gc c hc) (by omega) V.cyc (fun _ _ h => V.cyc.inj h)
    (mem_S_Gc_of_cyc hc) rankV parentG ?_ ?_ ?_
  · intro x; cases x <;> simp [rankV]
  · intro x y hr hadj hle
    rw [Gc_adj_iff] at hadj
    rcases hadj with ⟨hmem, _⟩
    simp only [S_Gc, E_cyc, E_comb, E_leavesG, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    cases x with
    | cyc i => simp [rankV] at hr
    | leaf k =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · simp [Sym2.eq_iff] at hj
      · rcases Sym2.eq_iff.mp hk' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp at h1
        · cases V.leaf.inj h1; exact h2
      · simp [Sym2.eq_iff, vcm2] at hp1
      · simp [Sym2.eq_iff] at hp2
    | pMid =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · simp [Sym2.eq_iff] at hj
      · simp [Sym2.eq_iff] at hk'
      · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp [vcm2] at h1
        · exact h2
      · rcases Sym2.eq_iff.mp hp2 with ⟨_, rfl⟩ | ⟨h1, _⟩
        · simp [rankV] at hle
        · simp at h1
    | pLeaf =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · simp [Sym2.eq_iff] at hj
      · simp [Sym2.eq_iff] at hk'
      · simp [Sym2.eq_iff, vcm2] at hp1
      · rcases Sym2.eq_iff.mp hp2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · exact h2
    | comb j =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j', hj', hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp [vcm1] at h1
        · have hj0 : j.val = 0 := congrArg Fin.val (V.comb.inj h1)
          simp [parentG, hj0, h2]
      · rcases Sym2.eq_iff.mp hjj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · have hv := congrArg Fin.val (V.comb.inj h1); dsimp at hv; dsimp [rankV] at hle; omega
        · have hv : j.val = j' + 1 := congrArg Fin.val (V.comb.inj h1)
          have hj0 : j.val ≠ 0 := by omega
          simp only [parentG, hj0, ↓reduceIte]
          congr 1; ext; dsimp; omega
      · rcases Sym2.eq_iff.mp hj' with ⟨h1, rfl⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val (V.comb.inj h1); simp [rankV] at hle; omega
        · simp at h1
      · simp [Sym2.eq_iff] at hk'
      · simp [Sym2.eq_iff, vcm2] at hp1
      · simp [Sym2.eq_iff] at hp2
    | combLeaf j =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j', hj', hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · rcases Sym2.eq_iff.mp hj' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp at h1
        · cases V.combLeaf.inj h1; exact h2
      · simp [Sym2.eq_iff] at hk'
      · simp [Sym2.eq_iff, vcm2] at hp1
      · simp [Sym2.eq_iff] at hp2
  · intro i j hadj
    rw [Gc_adj_iff] at hadj
    rcases hadj with ⟨hmem, _⟩
    simp only [S_Gc, E_comb, E_leavesG, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with (((hcyc | ((h0 | ⟨j', _, hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
    · exact cyc_only_of_E_cyc hc i j hcyc
    · simp [Sym2.eq_iff, vcm1, w0] at h0
    · simp [Sym2.eq_iff] at hjj
    · simp [Sym2.eq_iff] at hj'
    · simp [Sym2.eq_iff] at hk'
    · simp [Sym2.eq_iff, vcm2] at hp1
    · simp [Sym2.eq_iff] at hp2

lemma Hc_girth {c : ℕ} (hc : 4 ≤ c) : (Hc c hc).girth = c := by
  let parentH : V c → V c := fun x => match x with
    | .cyc _ => v0 hc
    | .leaf k => .cyc ⟨k.val + 2, by omega⟩
    | .pMid => v1 hc
    | .pLeaf => .pMid
    | .comb j => if j.val = 0 then vcm1 hc else .comb ⟨j.val - 1, by omega⟩
    | .combLeaf j => .comb j
  refine girth_eq_of_peeling (Hc c hc) (by omega) V.cyc (fun _ _ h => V.cyc.inj h)
    (mem_S_Hc_of_cyc hc) rankV parentH ?_ ?_ ?_
  · intro x; cases x <;> simp [rankV]
  · intro x y hr hadj hle
    rw [Hc_adj_iff] at hadj
    rcases hadj with ⟨hmem, _⟩
    simp only [S_Hc, E_cyc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    cases x with
    | cyc i => simp [rankV] at hr
    | leaf k =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · simp [Sym2.eq_iff] at hj
      · rcases Sym2.eq_iff.mp hk' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp at h1
        · cases V.leaf.inj h1; exact h2
      · simp [Sym2.eq_iff, v1] at hp1
      · simp [Sym2.eq_iff] at hp2
    | pMid =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · simp [Sym2.eq_iff] at hj
      · simp [Sym2.eq_iff] at hk'
      · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp [v1] at h1
        · exact h2
      · rcases Sym2.eq_iff.mp hp2 with ⟨_, rfl⟩ | ⟨h1, _⟩
        · simp [rankV] at hle
        · simp at h1
    | pLeaf =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · simp [Sym2.eq_iff] at hj
      · simp [Sym2.eq_iff] at hk'
      · simp [Sym2.eq_iff, v1] at hp1
      · rcases Sym2.eq_iff.mp hp2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · exact h2
    | comb j =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j', hj', hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp [vcm1] at h1
        · have hj0 : j.val = 0 := congrArg Fin.val (V.comb.inj h1)
          simp [parentH, hj0, h2]
      · rcases Sym2.eq_iff.mp hjj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · have hv := congrArg Fin.val (V.comb.inj h1); dsimp at hv; dsimp [rankV] at hle; omega
        · have hv : j.val = j' + 1 := congrArg Fin.val (V.comb.inj h1)
          have hj0 : j.val ≠ 0 := by omega
          simp only [parentH, hj0, ↓reduceIte]
          congr 1; ext; dsimp; omega
      · rcases Sym2.eq_iff.mp hj' with ⟨h1, rfl⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val (V.comb.inj h1); simp [rankV] at hle; omega
        · simp at h1
      · simp [Sym2.eq_iff] at hk'
      · simp [Sym2.eq_iff, v1] at hp1
      · simp [Sym2.eq_iff] at hp2
    | combLeaf j =>
      rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j', hj', hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
      · simp [Sym2.eq_iff] at hi
      · simp [Sym2.eq_iff, vcm1, w0] at h0
      · simp [Sym2.eq_iff] at hjj
      · rcases Sym2.eq_iff.mp hj' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp at h1
        · cases V.combLeaf.inj h1; exact h2
      · simp [Sym2.eq_iff] at hk'
      · simp [Sym2.eq_iff, v1] at hp1
      · simp [Sym2.eq_iff] at hp2
  · intro i j hadj
    rw [Hc_adj_iff] at hadj
    rcases hadj with ⟨hmem, _⟩
    simp only [S_Hc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with (((hcyc | ((h0 | ⟨j', _, hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
    · exact cyc_only_of_E_cyc hc i j hcyc
    · simp [Sym2.eq_iff, vcm1, w0] at h0
    · simp [Sym2.eq_iff] at hjj
    · simp [Sym2.eq_iff] at hj'
    · simp [Sym2.eq_iff] at hk'
    · simp [Sym2.eq_iff, v1] at hp1
    · simp [Sym2.eq_iff] at hp2

lemma Hc_adj_cyc_only {c : ℕ} (hc : 4 ≤ c) (i : Fin c) (t : V c)
    (ht : s(.cyc i, t) ∈ E_cyc c hc) :
    t = .cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∨
    t = .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩ := by
  rcases ht with ⟨k, hk⟩
  rcases Sym2.eq_iff.mp hk with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · left; congr 1; exact congrArg (fun m : Fin c => (⟨(m.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c)) (V.cyc.inj h1).symm
  · right
    have hv : i.val = (k.val + 1) % c := congrArg Fin.val (V.cyc.inj h1)
    congr 1; ext; dsimp
    have hklt := k.isLt; have hilt := i.isLt
    by_cases hlast : k.val + 1 = c
    · rw [hlast, Nat.mod_self] at hv; rw [hv]; simp [Nat.mod_eq_of_lt (by omega : c - 1 < c)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      have : i.val + c - 1 = k.val + c := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma not_four_distinct_in_three {α : Type*} {a b d e p q r : α}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (ha : a = p ∨ a = q ∨ a = r)
    (hb : b = p ∨ b = q ∨ b = r)
    (hd : d = p ∨ d = q ∨ d = r)
    (he : e = p ∨ e = q ∨ e = r) : False := by
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with h1 | h1 | h1 <;>
  rcases hd with h2 | h2 | h2 <;>
  rcases he with h3 | h3 | h3 <;>
  simp_all

lemma Gc_not_iso_Hc {c : ℕ} (hc : 4 ≤ c) : ¬ Nonempty (Gc c hc ≃g Hc c hc) := by
  rintro ⟨φ⟩
  -- In Gc: vcm2 has 4 distinct neighbors: cyc (c-3), vcm1, acm3, pMid
  -- and pMid has only neighbors vcm2 and pLeaf, and pLeaf has only neighbor pMid.
  let x := φ (vcm2 hc)
  let y := φ .pMid
  let z := φ .pLeaf
  let p1 := φ (.cyc ⟨c - 3, by omega⟩)
  let p2 := φ (vcm1 hc)
  let p3 := φ (acm3 hc)
  let p4 := φ .pMid
  have hxp1 : (Hc c hc).Adj x p1 := by
    refine φ.map_rel_iff.mpr ?_
    have hadj := mem_S_Gc_of_cyc hc ⟨c - 3, by omega⟩
    have hmod : (c - 3 + 1) % c = c - 2 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hadj' : (Gc c hc).Adj (.cyc ⟨c - 3, by omega⟩) (vcm2 hc) := by
      simpa [vcm2, hmod] using hadj
    exact hadj'.symm
  have hxp2 : (Hc c hc).Adj x p2 := by
    refine φ.map_rel_iff.mpr ?_
    have hadj := mem_S_Gc_of_cyc hc ⟨c - 2, by omega⟩
    have hmod : (c - 2 + 1) % c = c - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [vcm2, vcm1, hmod] using hadj
  have hxp3 : (Hc c hc).Adj x p3 := by
    refine φ.map_rel_iff.mpr ?_
    rw [Gc_adj_iff]
    refine ⟨Or.inl (Or.inr ⟨⟨c - 3, by omega⟩, ?_⟩), by simp [vcm2, acm3]⟩
    have : c - 3 + 1 = c - 2 := by omega
    simp [vcm2, acm3, this]
  have hxp4 : (Hc c hc).Adj x p4 := by
    refine φ.map_rel_iff.mpr ?_
    rw [Gc_adj_iff]; exact ⟨Or.inr (Or.inl rfl), by simp [vcm2]⟩
  have hxy : (Hc c hc).Adj x y := hxp4
  have hyz : (Hc c hc).Adj y z := by
    refine φ.map_rel_iff.mpr ?_
    rw [Gc_adj_iff]; exact ⟨Or.inr (Or.inr rfl), by simp⟩
  have hxz : x ≠ z := fun h => by have := φ.injective h; simp [vcm2] at this
  have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val (V.cyc.inj (φ.injective h)); dsimp [vcm1] at this; omega
  have h13 : p1 ≠ p3 := fun h => by have := φ.injective h; simp [acm3] at this
  have h14 : p1 ≠ p4 := fun h => by have := φ.injective h; simp at this
  have h23 : p2 ≠ p3 := fun h => by have := φ.injective h; simp [vcm1, acm3] at this
  have h24 : p2 ≠ p4 := fun h => by have := φ.injective h; simp [vcm1] at this
  have h34 : p3 ≠ p4 := fun h => by have := φ.injective h; simp [acm3] at this
  -- Every neighbor of y in Hc is x or z
  have hy_nbr : ∀ t : V c, (Hc c hc).Adj y t → t = x ∨ t = z := by
    intro t ht
    have ht' : (Gc c hc).Adj .pMid (φ.symm t) := by
      simpa [y] using φ.symm.map_rel_iff.mpr ht
    rw [Gc_adj_iff] at ht'
    rcases ht' with ⟨hmem, _⟩
    simp only [S_Gc, E_cyc, E_comb, E_leavesG, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
    · simp [Sym2.eq_iff] at hi
    · simp [Sym2.eq_iff, vcm1, w0] at h0
    · simp [Sym2.eq_iff] at hjj
    · simp [Sym2.eq_iff] at hj
    · simp [Sym2.eq_iff] at hk
    · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [vcm2] at h1
      · left; exact (φ.apply_symm_apply t).symm.trans (congrArg φ h2)
    · rcases Sym2.eq_iff.mp hp2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · right; exact (φ.apply_symm_apply t).symm.trans (congrArg φ h2)
      · simp at h1
  -- Every neighbor of z in Hc is y
  have hz_nbr : ∀ t : V c, (Hc c hc).Adj z t → t = y := by
    intro t ht
    have ht' : (Gc c hc).Adj .pLeaf (φ.symm t) := by
      simpa [z] using φ.symm.map_rel_iff.mpr ht
    rw [Gc_adj_iff] at ht'
    rcases ht' with ⟨hmem, _⟩
    simp only [S_Gc, E_cyc, E_comb, E_leavesG, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
    · simp [Sym2.eq_iff] at hi
    · simp [Sym2.eq_iff, vcm1, w0] at h0
    · simp [Sym2.eq_iff] at hjj
    · simp [Sym2.eq_iff] at hj
    · simp [Sym2.eq_iff] at hk
    · simp [Sym2.eq_iff, vcm2] at hp1
    · rcases Sym2.eq_iff.mp hp2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · exact (φ.apply_symm_apply t).symm.trans (congrArg φ h2)
  -- Step 1: x must equal vcm1 hc (every other vertex in Hc has <= 3 neighbors)
  have hx_eq : x = vcm1 hc := by
    by_contra hne
    have hle3 : ∃ a b d : V c, ∀ t : V c, (Hc c hc).Adj x t → t = a ∨ t = b ∨ t = d := by
      cases hx : x with
      | cyc i =>
        have hi_ne : i.val ≠ c - 1 := fun hv => hne (by rw [hx]; exact congrArg V.cyc (Fin.ext hv))
        by_cases hi1 : i.val = 1
        · refine ⟨.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩,
                  .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩, .pMid, fun t ht => ?_⟩
          rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
          simp only [S_Hc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with (((hcyc | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
          · rcases Hc_adj_cyc_only hc i t hcyc with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
            · simp [w0] at h1
          · simp [Sym2.eq_iff] at hjj
          · simp [Sym2.eq_iff] at hj
          · rcases Sym2.eq_iff.mp hk with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val (V.cyc.inj h1); dsimp at this; omega
            · simp at h1
          · rcases Sym2.eq_iff.mp hp1 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr h2)
            · simp at h1
          · simp [Sym2.eq_iff] at hp2
        · by_cases hi0 : i.val = 0
          · refine ⟨.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩,
                    .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩, v0 hc, fun t ht => ?_⟩
            rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
            simp only [S_Hc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with (((hcyc | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
            · rcases Hc_adj_cyc_only hc i t hcyc with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
              · simp [w0] at h1
            · simp [Sym2.eq_iff] at hjj
            · simp [Sym2.eq_iff] at hj
            · rcases Sym2.eq_iff.mp hk with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp at this; omega
              · simp at h1
            · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v1] at this; omega
              · simp at h1
            · simp [Sym2.eq_iff] at hp2
          · refine ⟨.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩,
                    .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩,
                    .leaf ⟨i.val - 2, by omega⟩, fun t ht => ?_⟩
            rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
            simp only [S_Hc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with (((hcyc | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
            · rcases Hc_adj_cyc_only hc i t hcyc with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
              · simp [w0] at h1
            · simp [Sym2.eq_iff] at hjj
            · simp [Sym2.eq_iff] at hj
            · rcases Sym2.eq_iff.mp hk with ⟨h1, rfl⟩ | ⟨h1, _⟩
              · right; right; congr 1; ext; dsimp
                have := congrArg Fin.val (V.cyc.inj h1); dsimp at this; omega
              · simp at h1
            · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v1] at this; omega
              · simp at h1
            · simp [Sym2.eq_iff] at hp2
      | leaf k =>
        refine ⟨.cyc ⟨k.val + 2, by omega⟩, v0 hc, v0 hc, fun t ht => ?_⟩
        rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
        simp only [S_Hc, E_cyc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
        · simp [Sym2.eq_iff] at hi
        · simp [Sym2.eq_iff, vcm1, w0] at h0
        · simp [Sym2.eq_iff] at hjj
        · simp [Sym2.eq_iff] at hj
        · rcases Sym2.eq_iff.mp hk' with ⟨h1, _⟩ | ⟨h1, h2⟩
          · simp at h1
          · cases V.leaf.inj h1; exact Or.inl h2
        · simp [Sym2.eq_iff, v1] at hp1
        · simp [Sym2.eq_iff] at hp2
      | pMid =>
        refine ⟨v1 hc, .pLeaf, v0 hc, fun t ht => ?_⟩
        rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
        simp only [S_Hc, E_cyc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
        · simp [Sym2.eq_iff] at hi
        · simp [Sym2.eq_iff, vcm1, w0] at h0
        · simp [Sym2.eq_iff] at hjj
        · simp [Sym2.eq_iff] at hj
        · simp [Sym2.eq_iff] at hk'
        · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp [v1] at h1
          · exact Or.inl h2
        · rcases Sym2.eq_iff.mp hp2 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl h2)
          · simp at h1
      | pLeaf =>
        refine ⟨.pMid, v0 hc, v0 hc, fun t ht => ?_⟩
        rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
        simp only [S_Hc, E_cyc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
        · simp [Sym2.eq_iff] at hi
        · simp [Sym2.eq_iff, vcm1, w0] at h0
        · simp [Sym2.eq_iff] at hjj
        · simp [Sym2.eq_iff] at hj
        · simp [Sym2.eq_iff] at hk'
        · simp [Sym2.eq_iff, v1] at hp1
        · rcases Sym2.eq_iff.mp hp2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · exact Or.inl h2
      | comb j =>
        refine ⟨if j.val = 0 then vcm1 hc else .comb ⟨j.val - 1, by omega⟩,
                if hj1 : j.val + 1 < c - 2 then .comb ⟨j.val + 1, hj1⟩ else v0 hc,
                .combLeaf j, fun t ht => ?_⟩
        rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
        simp only [S_Hc, E_cyc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j', hj', hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
        · simp [Sym2.eq_iff] at hi
        · rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, h2⟩
          · simp [vcm1] at h1
          · have hj0 : j.val = 0 := congrArg Fin.val (V.comb.inj h1)
            left; simp [hj0, h2]
        · rcases Sym2.eq_iff.mp hjj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hv : j.val = j' := congrArg Fin.val (V.comb.inj h1)
            right; left; have hj1 : j.val + 1 < c - 2 := by omega
            simp only [hj1, ↓reduceDIte]; congr 1; ext; dsimp; omega
          · have hv : j.val = j' + 1 := congrArg Fin.val (V.comb.inj h1)
            left; have hj0 : j.val ≠ 0 := by omega
            simp only [hj0, ↓reduceIte]; congr 1; ext; dsimp; omega
        · rcases Sym2.eq_iff.mp hj' with ⟨h1, rfl⟩ | ⟨h1, _⟩
          · cases V.comb.inj h1; exact Or.inr (Or.inr rfl)
          · simp at h1
        · simp [Sym2.eq_iff] at hk'
        · simp [Sym2.eq_iff, v1] at hp1
        · simp [Sym2.eq_iff] at hp2
      | combLeaf j =>
        refine ⟨.comb j, v0 hc, v0 hc, fun t ht => ?_⟩
        rw [Hc_adj_iff] at ht; rcases ht with ⟨hmem, _⟩
        simp only [S_Hc, E_cyc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j', _, hjj⟩) | ⟨j', hj'⟩)) | ⟨k', hk'⟩) | (hp1 | hp2))
        · simp [Sym2.eq_iff] at hi
        · simp [Sym2.eq_iff, vcm1, w0] at h0
        · simp [Sym2.eq_iff] at hjj
        · rcases Sym2.eq_iff.mp hj' with ⟨h1, _⟩ | ⟨h1, h2⟩
          · simp at h1
          · cases V.combLeaf.inj h1; exact Or.inl h2
        · simp [Sym2.eq_iff] at hk'
        · simp [Sym2.eq_iff, v1] at hp1
        · simp [Sym2.eq_iff] at hp2
    obtain ⟨a, b, d, hnbr⟩ := hle3
    exact not_four_distinct_in_three h12 h13 h14 h23 h24 h34
      (hnbr p1 hxp1) (hnbr p2 hxp2) (hnbr p3 hxp3) (hnbr p4 hxp4)
  -- Step 2: y is a neighbor of x = vcm1 hc, so y ∈ {v0, vcm2, acm3, w0}
  rw [hx_eq] at hxy hxz hy_nbr
  have hy_cases : y = v0 hc ∨ y = vcm2 hc ∨ y = acm3 hc ∨ y = w0 hc := by
    rw [Hc_adj_iff] at hxy; rcases hxy with ⟨hmem, _⟩
    simp only [S_Hc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with (((hcyc | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
    · rcases Hc_adj_cyc_only hc ⟨c - 1, by omega⟩ y hcyc with h | h
      · left; rw [h]; simp [v0, show (c - 1 + 1) % c = 0 by rw [show c - 1 + 1 = c by omega, Nat.mod_self]]
      · right; left; rw [h]; simp only [vcm2]
        have hmod : (c - 1 + c - 1) % c = c - 2 := by
          have h1 : c - 1 + c - 1 = (c - 2) + c := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact congrArg V.cyc (Fin.ext hmod)
    · rcases Sym2.eq_iff.mp h0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inr (Or.inr h2))
      · simp [vcm1, w0] at h1
    · simp [vcm1] at hjj
    · simp [vcm1] at hj
    · rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, _⟩
      · right; right; left
        have hv : c - 1 = k.val + 2 := congrArg Fin.val (V.cyc.inj h1)
        exact h2.trans (congrArg V.leaf (Fin.ext (by dsimp [acm3]; omega)))
      · simp [vcm1] at h1
    · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1, v1] at this; omega
      · simp [vcm1] at h1
    · simp [Sym2.eq_iff, vcm1] at hp2
  -- Eliminate all 4 cases for y
  rcases hy_cases with hy0 | hy2 | hya | hyw
  · -- y = v0: then z must be v1, but v1 is adjacent to pMid != v0
    rw [hy0] at hyz hz_nbr
    have hz1 : z = v1 hc := by
      rw [Hc_adj_iff] at hyz; rcases hyz with ⟨hmem, _⟩
      simp only [S_Hc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with (((hcyc | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
      · rcases Hc_adj_cyc_only hc ⟨0, by omega⟩ z hcyc with h | h
        · rw [h]; simp [v1, Nat.mod_eq_of_lt (by omega : 1 < c)]
        · exfalso; apply hxz; rw [h]; simp [vcm1, Nat.mod_eq_of_lt (by omega : c - 1 < c)]
      · rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v0, vcm1] at this; omega
        · simp [v0, w0] at h1
      · simp [Sym2.eq_iff, v0] at hjj
      · simp [Sym2.eq_iff, v0] at hj
      · rcases Sym2.eq_iff.mp hk with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v0] at this; omega
        · simp [v0] at h1
      · rcases Sym2.eq_iff.mp hp1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v0, v1] at this; omega
        · simp [v0] at h1
      · simp [Sym2.eq_iff, v0] at hp2
    rw [hz1] at hz_nbr
    have hbad : (Hc c hc).Adj (v1 hc) .pMid := by
      rw [Hc_adj_iff]; exact ⟨Or.inr (Or.inl rfl), by simp [v1]⟩
    have := hz_nbr .pMid hbad
    simp [v0] at this
  · -- y = vcm2: has 3 distinct neighbors vcm1, cyc(c-3), leaf(c-4), contradicting hy_nbr
    rw [hy2] at hy_nbr
    have ha : (Hc c hc).Adj (vcm2 hc) (.cyc ⟨c - 3, by omega⟩) := by
      have hadj := mem_S_Hc_of_cyc hc ⟨c - 3, by omega⟩
      have hmod : (c - 3 + 1) % c = c - 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact (by simpa [vcm2, hmod] using hadj : (Hc c hc).Adj (.cyc ⟨c - 3, by omega⟩) (vcm2 hc)).symm
    have hb : (Hc c hc).Adj (vcm2 hc) (.leaf ⟨c - 4, by omega⟩) := by
      rw [Hc_adj_iff]
      refine ⟨Or.inl (Or.inr ⟨⟨c - 4, by omega⟩, ?_⟩), by simp [vcm2]⟩
      have : c - 4 + 2 = c - 2 := by omega
      simp [vcm2, this]
    rcases hy_nbr _ ha with h1 | h1
    · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
    · rcases hy_nbr _ hb with h2 | h2
      · simp [vcm1] at h2
      · have h12 := h1.trans h2.symm; simp at h12
  · -- y = acm3: only neighbor is vcm1, contradicting hyz and hxz
    rw [hya] at hyz
    rw [Hc_adj_iff] at hyz; rcases hyz with ⟨hmem, _⟩
    simp only [S_Hc, E_cyc, E_comb, E_leavesH, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with (((⟨i, hi⟩ | ((h0 | ⟨j, _, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
    · simp [Sym2.eq_iff, acm3] at hi
    · simp [Sym2.eq_iff, acm3, vcm1, w0] at h0
    · simp [Sym2.eq_iff, acm3] at hjj
    · simp [Sym2.eq_iff, acm3] at hj
    · rcases Sym2.eq_iff.mp hk with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [acm3] at h1
      · apply hxz
        have hv : c - 3 = k.val := congrArg Fin.val (V.leaf.inj h1)
        exact (congrArg V.cyc (Fin.ext (by dsimp [vcm1]; omega))).trans h2.symm
    · simp [Sym2.eq_iff, acm3, v1] at hp1
    · simp [Sym2.eq_iff, acm3] at hp2
  · -- y = w0: has 3 distinct neighbors vcm1, comb 1, combLeaf 0, contradicting hy_nbr
    rw [hyw] at hy_nbr
    have ha : (Hc c hc).Adj (w0 hc) (.comb ⟨1, by omega⟩) := by
      rw [Hc_adj_iff]
      refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨0, by omega, rfl⟩)))), ?_⟩
      intro h; have := congrArg Fin.val (V.comb.inj h); dsimp [w0] at this; omega
    have hb : (Hc c hc).Adj (w0 hc) (.combLeaf ⟨0, by omega⟩) := by
      rw [Hc_adj_iff]
      exact ⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩))), by simp [w0]⟩
    rcases hy_nbr _ ha with h1 | h1
    · simp [vcm1] at h1
    · rcases hy_nbr _ hb with h2 | h2
      · simp [vcm1] at h2
      · have h12 := h1.trans h2.symm; simp at h12

/-! ## Section 4B: The 6-Slide, 7-Isomorphism Proof of X(Gc) = X(Hc) -/

def E_midCyc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (i : ℕ) (hi : 1 ≤ i ∧ i + 1 ≤ c - 2),
      e = s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) }

def E_combSpine (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (j : ℕ) (hj : j + 1 < c - 2), e = s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩) }

def E_combLeaves (c : ℕ) : Set (Sym2 (V c)) :=
  { e | ∃ j : Fin (c - 2), e = s(.comb j, .combLeaf j) }

def E_core (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_midCyc c hc ∪ E_combSpine c hc ∪ E_combLeaves c ∪ {s(.pMid, .pLeaf)}

def E_lg_noLast (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (k : ℕ) (hk : k < c - 3), e = s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) }

def E_lg_noFirst (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (k : ℕ) (hk : 1 ≤ k ∧ k < c - 2), e = s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, hk.2⟩) }

def E_lh_noLast (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (k : ℕ) (hk : k < c - 3), e = s(.cyc ⟨k + 2, by omega⟩, .leaf ⟨k, by omega⟩) }

lemma E_cyc_eq {c : ℕ} (hc : 4 ≤ c) :
    E_cyc c hc = insert s(v1 hc, v0 hc)
      (insert s(v0 hc, vcm1 hc) (insert s(vcm2 hc, vcm1 hc) (E_midCyc c hc))) := by
  ext e
  simp only [E_cyc, E_midCyc, Set.mem_insert_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · left
      have h2 : (⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [h0, Nat.mod_eq_of_lt (by omega)])
      have h1 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [h2, h1, Sym2.eq_swap]; rfl
    · by_cases hm1 : i.val = c - 1
      · right; left
        have h2 : (⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hm1, show c - 1 + 1 = c by omega, Nat.mod_self])
        have h1 : i = ⟨c - 1, by omega⟩ := Fin.ext hm1
        rw [h2, h1, Sym2.eq_swap]; rfl
      · by_cases hm2 : i.val = c - 2
        · right; right; left
          have h2 : (⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨c - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hm2, show c - 2 + 1 = c - 1 by omega, Nat.mod_eq_of_lt (by omega)])
          have h1 : i = ⟨c - 2, by omega⟩ := Fin.ext hm2
          rw [h2, h1]; rfl
        · right; right; right
          refine ⟨i.val, ⟨by omega, by omega⟩, ?_⟩
          have hmod : (i.val + 1) % c = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          congr 2
          exact Fin.ext (by dsimp; exact hmod)
  · rintro (rfl | rfl | rfl | ⟨i, hi, rfl⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hmod : (0 + 1) % c = 1 := Nat.mod_eq_of_lt (by omega)
      rw [Sym2.eq_swap]; exact congrArg (fun x => s(v0 hc, V.cyc x)) (Fin.ext (by dsimp; exact hmod.symm))
    · refine ⟨⟨c - 1, by omega⟩, ?_⟩
      have hmod : (c - 1 + 1) % c = 0 := by rw [show c - 1 + 1 = c by omega, Nat.mod_self]
      rw [Sym2.eq_swap]; exact congrArg (fun x => s(vcm1 hc, V.cyc x)) (Fin.ext (by dsimp; exact hmod.symm))
    · refine ⟨⟨c - 2, by omega⟩, ?_⟩
      have hmod : (c - 2 + 1) % c = c - 1 := by
        rw [show c - 2 + 1 = c - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      exact congrArg (fun x => s(vcm2 hc, V.cyc x)) (Fin.ext (by dsimp; exact hmod.symm))
    · refine ⟨⟨i, by omega⟩, ?_⟩
      have hmod : (i + 1) % c = i + 1 := Nat.mod_eq_of_lt (by omega)
      exact congrArg (fun x => s(V.cyc ⟨i, by omega⟩, V.cyc x)) (Fin.ext (by dsimp; exact hmod.symm))

lemma E_leavesG_eq_noLast {c : ℕ} (hc : 4 ≤ c) :
    E_leavesG c hc = insert s(acm3 hc, vcm2 hc) (E_lg_noLast c hc) := by
  ext e
  simp only [E_leavesG, E_lg_noLast, Set.mem_insert_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hlast : k.val = c - 3
    · left
      have hk : k = ⟨c - 3, by omega⟩ := Fin.ext hlast
      rw [hk, Sym2.eq_swap]
      have hk1 : c - 3 + 1 = c - 2 := by omega
      simp [vcm2, acm3, hk1]
    · right; exact ⟨k.val, by omega, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨⟨c - 3, by omega⟩, ?_⟩
      rw [Sym2.eq_swap]
      have : c - 3 + 1 = c - 2 := by omega
      simp [vcm2, acm3, this]
    · exact ⟨⟨k, by omega⟩, rfl⟩

lemma E_leavesG_eq_noFirst {c : ℕ} (hc : 4 ≤ c) :
    E_leavesG c hc = insert s(v1 hc, a0 hc) (E_lg_noFirst c hc) := by
  ext e
  simp only [E_leavesG, E_lg_noFirst, Set.mem_insert_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases h0 : k.val = 0
    · left
      have hk : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hk]; rfl
    · right; exact ⟨k.val, ⟨by omega, k.isLt⟩, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨k, hk.2⟩, rfl⟩

lemma E_leavesH_eq_noLast {c : ℕ} (hc : 4 ≤ c) :
    E_leavesH c hc = insert s(acm3 hc, vcm1 hc) (E_lh_noLast c hc) := by
  ext e
  simp only [E_leavesH, E_lh_noLast, Set.mem_insert_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hlast : k.val = c - 3
    · left
      have hk : k = ⟨c - 3, by omega⟩ := Fin.ext hlast
      rw [hk, Sym2.eq_swap]
      have hk2 : c - 3 + 2 = c - 1 := by omega
      simp [vcm1, acm3, hk2]
    · right; exact ⟨k.val, by omega, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨⟨c - 3, by omega⟩, ?_⟩
      rw [Sym2.eq_swap]
      have : c - 3 + 2 = c - 1 := by omega
      simp [vcm1, acm3, this]
    · exact ⟨⟨k, by omega⟩, rfl⟩

-- The 6 flat slide base edge sets
def S_F1 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesG c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, vcm1 hc), s(vcm2 hc, .pMid)}

def S_F2 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesH c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, vcm1 hc), s(v1 hc, .pMid)}

def S_F3 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_lg_noLast c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, .pMid), s(v1 hc, vcm1 hc)}

def S_F4 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesG c hc ∪ {s(vcm1 hc, w0 hc), s(v1 hc, v0 hc)}

def S_F5 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_lg_noFirst c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, .pMid), s(vcm1 hc, .pMid)}

def S_F6 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesH c hc ∪ {s(vcm2 hc, vcm1 hc), s(v1 hc, .pMid)}

-- The 6 set identities connecting S_F1..S_F6
lemma S_Gc_eq_F1 {c : ℕ} (hc : 4 ≤ c) :
    insert s(v0 hc, vcm1 hc) (insert s(v1 hc, v0 hc) (S_F1 c hc)) = S_Gc c hc := by
  ext e
  simp only [S_Gc, S_F1, E_cyc_eq hc, E_comb, E_core, E_combSpine, E_combLeaves,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma S_Hc_eq_F2 {c : ℕ} (hc : 4 ≤ c) :
    insert s(v0 hc, v1 hc) (insert s(vcm1 hc, v0 hc) (S_F2 c hc)) = S_Hc c hc := by
  ext e
  have h1 : s(v0 hc, v1 hc) = s(v1 hc, v0 hc) := Sym2.eq_swap
  have h2 : s(vcm1 hc, v0 hc) = s(v0 hc, vcm1 hc) := Sym2.eq_swap
  simp only [S_Hc, S_F2, E_cyc_eq hc, E_comb, E_core, E_combSpine, E_combLeaves, h1, h2,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma S_D2G_eq_F3 {c : ℕ} (hc : 4 ≤ c) :
    insert s(vcm2 hc, vcm1 hc) (insert s(acm3 hc, vcm2 hc) (S_F3 c hc)) =
      insert s(v1 hc, vcm1 hc) (S_F1 c hc) := by
  ext e
  simp only [S_F1, S_F3, E_leavesG_eq_noLast hc,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma S_D1G_eq_F4 {c : ℕ} (hc : 4 ≤ c) :
    insert s(vcm2 hc, .pMid) (insert s(vcm1 hc, vcm2 hc) (S_F4 c hc)) =
      insert s(v1 hc, v0 hc) (S_F1 c hc) := by
  ext e
  have h1 : s(vcm1 hc, vcm2 hc) = s(vcm2 hc, vcm1 hc) := Sym2.eq_swap
  simp only [S_F1, S_F4, h1, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma S_P1_eq_F5 {c : ℕ} (hc : 4 ≤ c) :
    insert s(v1 hc, a0 hc) (insert s(v0 hc, v1 hc) (S_F5 c hc)) =
      insert s(vcm2 hc, .pMid) (insert s(vcm1 hc, .pMid) (S_F4 c hc)) := by
  ext e
  have h1 : s(v0 hc, v1 hc) = s(v1 hc, v0 hc) := Sym2.eq_swap
  simp only [S_F4, S_F5, E_leavesG_eq_noFirst hc, h1,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma S_D1H_eq_F6 {c : ℕ} (hc : 4 ≤ c) :
    insert s(vcm1 hc, v0 hc) (insert s(w0 hc, vcm1 hc) (S_F6 c hc)) =
      insert s(vcm1 hc, v0 hc) (S_F2 c hc) := by
  ext e
  have h1 : s(w0 hc, vcm1 hc) = s(vcm1 hc, w0 hc) := Sym2.eq_swap
  simp only [S_F2, S_F6, h1, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

-- === The 7 Explicit Bijections and Graph Isomorphisms ===

-- Helper: E_midCyc reversed by i ↦ c - 1 - i
lemma midCyc_rev {c : ℕ} (hc : 4 ≤ c) (i : ℕ) (hi : 1 ≤ i ∧ i + 1 ≤ c - 2) :
    s((V.cyc ⟨c - 1 - i, by omega⟩ : V c), .cyc ⟨c - 1 - (i + 1), by omega⟩) ∈ E_midCyc c hc := by
  refine ⟨c - 2 - i, ⟨by omega, by omega⟩, ?_⟩
  rw [Sym2.eq_swap]
  congr 1
  · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
  · exact congrArg V.cyc (Fin.ext (by dsimp; omega))

-- Iso 1: AcG (insert s(v0,vcm1) (insert s(v1,vcm1) S_F1)) ≃g AcH (insert s(v0,v1) (insert s(vcm1,v1) S_F2))
def e1Fun {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if i.val = 0 then acm3 hc
      else if i.val = c - 1 then vcm1 hc
      else .cyc ⟨c - 1 - i.val, by omega⟩
  | .leaf k =>
      if k.val = c - 3 then v0 hc
      else .leaf ⟨c - 4 - k.val, by omega⟩
  | x => x

lemma e1Fun_inv {c : ℕ} (hc : 4 ≤ c) (x : V c) : e1Fun hc (e1Fun hc x) = x := by
  cases x with
  | cyc i =>
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi]; simp [e1Fun, acm3, v0]
    · by_cases hm1 : i.val = c - 1
      · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1
        rw [hi]; have hne : c - 1 ≠ 0 := by omega
        simp [e1Fun, vcm1, hne]
      · have h1 : c - 1 - i.val ≠ 0 := by omega
        have h2 : c - 1 - i.val ≠ c - 1 := by omega
        simp [e1Fun, h0, hm1, h1, h2]
        exact Fin.ext (by dsimp; omega)
  | leaf k =>
    by_cases hlast : k.val = c - 3
    · have hk : k = ⟨c - 3, by omega⟩ := Fin.ext hlast
      rw [hk]; simp [e1Fun, v0, acm3]
    · have h1 : c - 4 - k.val ≠ c - 3 := by omega
      simp [e1Fun, hlast, h1]
      exact Fin.ext (by dsimp; omega)
  | pMid => rfl
  | pLeaf => rfl
  | comb j => rfl
  | combLeaf j => rfl

def e1Equiv {c : ℕ} (hc : 4 ≤ c) : V c ≃ V c :=
  ⟨e1Fun hc, e1Fun hc, e1Fun_inv hc, e1Fun_inv hc⟩

def iso1_AcG_AcH {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v0 hc, vcm1 hc) (insert s(v1 hc, vcm1 hc) (S_F1 c hc))) ≃g
    SimpleGraph.fromEdgeSet (insert s(v0 hc, v1 hc) (insert s(vcm1 hc, v1 hc) (S_F2 c hc))) := by
  refine isoOfSym2 _ _ (e1Equiv hc) ?_ ?_
  · intro p hp
    simp only [S_F1, S_F2, E_core, E_leavesG_eq_noLast hc, E_leavesH_eq_noLast hc,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((((hmid | hsp) | hcl) | rfl) | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl | rfl)
    · -- s(v0, vcm1) ↦ s(acm3, vcm1) ∈ E_leavesH
      right; right; left; right; left
      have hcm : c - 1 ≠ 0 := by omega
      simp [e1Equiv, e1Fun, v0, vcm1, acm3, hcm, Sym2.map_mk]
    · -- s(v1, vcm1) ↦ s(vcm2, vcm1)
      right; right; right; right; left
      simp only [e1Equiv, Equiv.coe_fn_mk, e1Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have hne0 : (1 : ℕ) ≠ 0 := by omega
      have hnem : (1 : ℕ) ≠ c - 1 := by omega
      have hcm : c - 1 ≠ 0 := by omega
      simp only [hne0, hnem, hcm, ↓reduceIte]; rfl
    · -- E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      right; right; left; left; left; left; left
      have h1 : i ≠ 0 := by omega
      have h2 : i ≠ c - 1 := by omega
      have h3 : i + 1 ≠ 0 := by omega
      have h4 : i + 1 ≠ c - 1 := by omega
      simpa [e1Equiv, e1Fun, h1, h2, h3, h4, Sym2.map_mk] using midCyc_rev hc i hi
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; right; left; left; left; left; right; exact ⟨j, hj, by simp [e1Equiv, e1Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; right; left; left; left; right; exact ⟨j, by simp [e1Equiv, e1Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; right; left; left; right; simp [e1Equiv, e1Fun, Sym2.map_mk]
    · -- s(acm3, vcm2) ↦ s(v0, v1)
      left
      simp only [e1Equiv, Equiv.coe_fn_mk, e1Fun, v0, v1, vcm2, acm3, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ c - 1 := by omega
      simp only [↓reduceIte, h1, h2]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- E_lg_noLast: s(cyc(k+1), leaf k) (k < c-3) ↦ s(cyc(c-2-k), leaf(c-4-k)) ∈ E_lh_noLast
      right; right; left; right; right
      refine ⟨c - 4 - k, by omega, ?_⟩
      simp only [e1Equiv, Equiv.coe_fn_mk, e1Fun, Sym2.map_mk]
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ c - 1 := by omega
      have h3 : k ≠ c - 3 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0) ↦ s(vcm1, w0)
      right; right; right; left
      have h1 : c - 1 ≠ 0 := by omega
      simp [e1Equiv, e1Fun, vcm1, w0, h1, Sym2.map_mk]
    · -- s(vcm2, vcm1) ↦ s(v1, vcm1) = s(vcm1, v1)
      right; left
      simp only [e1Equiv, Equiv.coe_fn_mk, e1Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ c - 1 := by omega
      have h3 : c - 1 ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      rw [Sym2.eq_swap]; congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm2, pMid) ↦ s(v1, pMid)
      right; right; right; right; right
      simp only [e1Equiv, Equiv.coe_fn_mk, e1Fun, v1, vcm2, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ c - 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
  · intro p hp
    simp only [S_F1, S_F2, E_core, E_leavesG_eq_noLast hc, E_leavesH_eq_noLast hc,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((((hmid | hsp) | hcl) | rfl) | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl | rfl)
    · -- s(v0, v1) ↦ s(acm3, vcm2)
      right; right; left; right; left
      simp only [e1Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e1Fun, v0, v1, vcm2, acm3, Sym2.map_mk]
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2 : (1 : ℕ) ≠ c - 1 := by omega
      simp only [↓reduceIte, h1, h2]; rfl
    · -- s(vcm1, v1) ↦ s(vcm1, vcm2) = s(vcm2, vcm1)
      right; right; right; right; left
      simp only [e1Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e1Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2 : (1 : ℕ) ≠ c - 1 := by omega
      have h3 : c - 1 ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      rw [Sym2.eq_swap]; rfl
    · -- E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      right; right; left; left; left; left; left
      have h1 : i ≠ 0 := by omega
      have h2 : i ≠ c - 1 := by omega
      have h3 : i + 1 ≠ 0 := by omega
      have h4 : i + 1 ≠ c - 1 := by omega
      simpa [e1Equiv, e1Fun, h1, h2, h3, h4, Sym2.map_mk] using midCyc_rev hc i hi
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; right; left; left; left; left; right; exact ⟨j, hj, by simp [e1Equiv, e1Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; right; left; left; left; right; exact ⟨j, by simp [e1Equiv, e1Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; right; left; left; right; simp [e1Equiv, e1Fun, Sym2.map_mk]
    · -- s(acm3, vcm1) ↦ s(v0, vcm1)
      left
      have h1 : c - 1 ≠ 0 := by omega
      simp [e1Equiv, e1Fun, v0, vcm1, acm3, h1, Sym2.map_mk]
    · -- E_lh_noLast: s(cyc(k+2), leaf k) (k < c-3) ↦ s(cyc(c-3-k), leaf(c-4-k)) ∈ E_lg_noLast
      right; right; left; right; right
      refine ⟨c - 4 - k, by omega, ?_⟩
      simp only [e1Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e1Fun, Sym2.map_mk]
      have h1 : k + 2 ≠ 0 := by omega
      have h2 : k + 2 ≠ c - 1 := by omega
      have h3 : k ≠ c - 3 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0) ↦ s(vcm1, w0)
      right; right; right; left
      have h1 : c - 1 ≠ 0 := by omega
      simp [e1Equiv, e1Fun, vcm1, w0, h1, Sym2.map_mk]
    · -- s(vcm2, vcm1) ↦ s(v1, vcm1)
      right; left
      simp only [e1Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e1Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ c - 1 := by omega
      have h3 : c - 1 ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(v1, pMid) ↦ s(vcm2, pMid)
      right; right; right; right; right
      simp only [e1Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e1Fun, v1, vcm2, Sym2.map_mk]
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2 : (1 : ℕ) ≠ c - 1 := by omega
      simp only [h1, h2, ↓reduceIte]; rfl

-- Involution e2 (used for BOTH Iso 2 and Iso 6!)
def e2Fun {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if i.val = 0 ∨ i.val = c - 1 then .cyc i
      else .cyc ⟨c - 1 - i.val, by omega⟩
  | .leaf k =>
      if k.val = c - 3 then .leaf k
      else .leaf ⟨c - 4 - k.val, by omega⟩
  | x => x

lemma e2Fun_inv {c : ℕ} (hc : 4 ≤ c) (x : V c) : e2Fun hc (e2Fun hc x) = x := by
  cases x with
  | cyc i =>
    dsimp [e2Fun]
    by_cases h : i.val = 0 ∨ i.val = c - 1
    · simp [h]
    · have h1 : ¬ (c - 1 - i.val = 0 ∨ c - 1 - i.val = c - 1) := by omega
      simp [h, h1]
      exact Fin.ext (by dsimp; omega)
  | leaf k =>
    dsimp [e2Fun]
    by_cases h : k.val = c - 3
    · simp [h]
    · have h1 : c - 4 - k.val ≠ c - 3 := by omega
      simp [h, h1]
      exact Fin.ext (by dsimp; omega)
  | pMid => rfl
  | pLeaf => rfl
  | comb j => rfl
  | combLeaf j => rfl

def e2Equiv {c : ℕ} (hc : 4 ≤ c) : V c ≃ V c :=
  ⟨e2Fun hc, e2Fun hc, e2Fun_inv hc, e2Fun_inv hc⟩

-- Iso 2: D2Gp (insert s(vcm2,vcm1) (insert s(acm3,vcm1) S_F3)) ≃g D2H (insert s(vcm1,v1) S_F2)
def iso2_D2Gp_D2H {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(vcm2 hc, vcm1 hc) (insert s(acm3 hc, vcm1 hc) (S_F3 c hc))) ≃g
    SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v1 hc) (S_F2 c hc)) := by
  refine isoOfSym2 _ _ (e2Equiv hc) ?_ ?_
  · intro p hp
    simp only [S_F2, S_F3, E_core, E_leavesH_eq_noLast hc,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl)
    · -- s(vcm2, vcm1) ↦ s(v1, vcm1) = s(vcm1, v1)
      left
      simp only [e2Equiv, Equiv.coe_fn_mk, e2Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : ¬ (c - 2 = 0 ∨ c - 2 = c - 1) := by omega
      simp only [h1, or_true, ↓reduceIte]
      rw [Sym2.eq_swap]; congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(acm3, vcm1) ↦ s(acm3, vcm1)
      right; left; right; left
      simp [e2Equiv, e2Fun, acm3, vcm1, Sym2.map_mk]
    · -- E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      right; left; left; left; left; left
      have h1 : ¬ (i = 0 ∨ i = c - 1) := by omega
      have h2 : i + 1 ≠ c - 1 := by omega
      simpa [e2Equiv, e2Fun, h1, h2, Sym2.map_mk] using midCyc_rev hc i hi
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; right; exact ⟨j, hj, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; left; left; left; right; exact ⟨j, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; left; left; right; simp [e2Equiv, e2Fun, Sym2.map_mk]
    · -- E_lg_noLast ↦ E_lh_noLast
      right; left; right; right
      refine ⟨c - 4 - k, by omega, ?_⟩
      simp only [e2Equiv, Equiv.coe_fn_mk, e2Fun, Sym2.map_mk]
      have h1 : ¬ (k + 1 = 0 ∨ k + 1 = c - 1) := by omega
      have h2 : k ≠ c - 3 := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0)
      right; right; left; simp [e2Equiv, e2Fun, vcm1, w0, Sym2.map_mk]
    · -- s(vcm2, pMid) ↦ s(v1, pMid)
      right; right; right; right
      simp only [e2Equiv, Equiv.coe_fn_mk, e2Fun, v1, vcm2, Sym2.map_mk]
      have h1 : ¬ (c - 2 = 0 ∨ c - 2 = c - 1) := by omega
      simp only [h1, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(v1, vcm1) ↦ s(vcm2, vcm1)
      right; right; right; left
      simp only [e2Equiv, Equiv.coe_fn_mk, e2Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : ¬ (1 = 0 ∨ 1 = c - 1) := by omega
      simp only [h1, or_true, ↓reduceIte]; rfl
  · intro p hp
    simp only [S_F2, S_F3, E_core, E_leavesH_eq_noLast hc,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl | rfl)
    · -- s(vcm1, v1) ↦ s(vcm1, vcm2) = s(vcm2, vcm1)
      left
      simp only [e2Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e2Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : ¬ (1 = 0 ∨ 1 = c - 1) := by omega
      simp only [h1, or_true, ↓reduceIte]
      rw [Sym2.eq_swap]; rfl
    · -- E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      right; right; left; left; left; left; left
      have h1 : ¬ (i = 0 ∨ i = c - 1) := by omega
      have h2 : i + 1 ≠ c - 1 := by omega
      simpa [e2Equiv, e2Fun, h1, h2, Sym2.map_mk] using midCyc_rev hc i hi
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; right; left; left; left; left; right; exact ⟨j, hj, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; right; left; left; left; right; exact ⟨j, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; right; left; left; right; simp [e2Equiv, e2Fun, Sym2.map_mk]
    · -- s(acm3, vcm1)
      right; left; simp [e2Equiv, e2Fun, acm3, vcm1, Sym2.map_mk]
    · -- E_lh_noLast ↦ E_lg_noLast
      right; right; left; right
      refine ⟨c - 4 - k, by omega, ?_⟩
      simp only [e2Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e2Fun, Sym2.map_mk]
      have h1 : ¬ (k + 2 = 0 ∨ k + 2 = c - 1) := by omega
      have h2 : k ≠ c - 3 := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0)
      right; right; right; left; simp [e2Equiv, e2Fun, vcm1, w0, Sym2.map_mk]
    · -- s(vcm2, vcm1) ↦ s(v1, vcm1)
      right; right; right; right; right
      simp only [e2Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e2Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : ¬ (c - 2 = 0 ∨ c - 2 = c - 1) := by omega
      simp only [h1, or_true, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(v1, pMid) ↦ s(vcm2, pMid)
      right; right; right; right; left
      simp only [e2Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e2Fun, v1, vcm2, Sym2.map_mk]
      have h1 : ¬ (1 = 0 ∨ 1 = c - 1) := by omega
      simp only [h1, ↓reduceIte]; rfl

-- Iso 3: Q1 (insert s(v0,v1) S_F5) ≃g TG (insert s(acm3,vcm2) S_F3)
def e3Fun {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if h0 : i.val = 0 then .pLeaf
      else if h1 : i.val = 1 then .pMid
      else if hm1 : i.val = c - 1 then vcm1 hc
      else .cyc ⟨c - i.val, by omega⟩
  | .leaf k =>
      if h0 : k.val = 0 then v0 hc
      else .leaf ⟨c - 2 - k.val, by omega⟩
  | .pMid => v1 hc
  | .pLeaf => a0 hc
  | x => x

def e3Inv {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if h0 : i.val = 0 then a0 hc
      else if h1 : i.val = 1 then .pMid
      else if hm1 : i.val = c - 1 then vcm1 hc
      else .cyc ⟨c - i.val, by omega⟩
  | .leaf k =>
      if h0 : k.val = 0 then .pLeaf
      else .leaf ⟨c - 2 - k.val, by omega⟩
  | .pMid => v1 hc
  | .pLeaf => v0 hc
  | x => x

def e3Equiv {c : ℕ} (hc : 4 ≤ c) : V c ≃ V c where
  toFun := e3Fun hc
  invFun := e3Inv hc
  left_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [e3Fun, e3Inv, v0]
      · by_cases h1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; simp [e3Fun, e3Inv, v1]
        · by_cases hm1 : i.val = c - 1
          · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [hi]
            have ha : c - 1 ≠ 0 := by omega
            have hb : c - 1 ≠ 1 := by omega
            simp [e3Fun, e3Inv, vcm1, ha, hb]
          · have ha : c - i.val ≠ 0 := by omega
            have hb : c - i.val ≠ 1 := by omega
            have hd : c - i.val ≠ c - 1 := by omega
            simp [e3Fun, e3Inv, h0, h1, hm1, ha, hb, hd]
            exact Fin.ext (by dsimp; omega)
    | leaf k =>
      by_cases h0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk]; simp [e3Fun, e3Inv, v0, a0]
      · have ha : c - 2 - k.val ≠ 0 := by omega
        simp [e3Fun, e3Inv, h0, ha]
        exact Fin.ext (by dsimp; omega)
    | pMid =>
      have h1 : (1 : ℕ) ≠ 0 := by omega
      simp [e3Fun, e3Inv, v1, h1]
    | pLeaf => simp [e3Fun, e3Inv, a0]
    | comb j => rfl
    | combLeaf j => rfl
  right_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [e3Fun, e3Inv, a0, v0]
      · by_cases h1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; simp [e3Fun, e3Inv, v1]
        · by_cases hm1 : i.val = c - 1
          · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [hi]
            have ha : c - 1 ≠ 0 := by omega
            have hb : c - 1 ≠ 1 := by omega
            simp [e3Fun, e3Inv, vcm1, ha, hb]
          · have ha : c - i.val ≠ 0 := by omega
            have hb : c - i.val ≠ 1 := by omega
            have hd : c - i.val ≠ c - 1 := by omega
            simp [e3Fun, e3Inv, h0, h1, hm1, ha, hb, hd]
            exact Fin.ext (by dsimp; omega)
    | leaf k =>
      by_cases h0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk]; simp [e3Fun, e3Inv, a0]
      · have ha : c - 2 - k.val ≠ 0 := by omega
        simp [e3Fun, e3Inv, h0, ha]
        exact Fin.ext (by dsimp; omega)
    | pMid =>
      have h1 : (1 : ℕ) ≠ 0 := by omega
      simp [e3Fun, e3Inv, v1, h1]
    | pLeaf => simp [e3Fun, e3Inv, v0]
    | comb j => rfl
    | combLeaf j => rfl

def iso3_Q1_TG {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v0 hc, v1 hc) (S_F5 c hc)) ≃g
    SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm2 hc) (S_F3 c hc)) := by
  refine isoOfSym2 _ _ (e3Equiv hc) ?_ ?_
  · intro p hp
    simp only [S_F5, S_F3, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl)
    · -- s(v0, v1) ↦ s(pLeaf, pMid)
      right; left; left; right
      have h1 : (1 : ℕ) ≠ 0 := by omega
      simp [e3Equiv, e3Fun, v0, v1, h1, Sym2.map_mk, Sym2.eq_swap]
    · -- E_midCyc: i=1 gives s(v1, v2) ↦ s(pMid, vcm2); i>=2 gives s(cyc(c-i), cyc(c-i-1)) ∈ E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      by_cases hi1 : i = 1
      · right; right; right; left
        subst hi1
        simp only [e3Equiv, Equiv.coe_fn_mk, e3Fun, vcm2, Sym2.map_mk]
        have h1 : (1 : ℕ) ≠ 0 := by omega
        have h2 : (2 : ℕ) ≠ 0 := by omega
        have h3 : (2 : ℕ) ≠ 1 := by omega
        have h4 : (2 : ℕ) ≠ c - 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        rw [Sym2.eq_swap]
      · right; left; left; left; left; left
        refine ⟨c - 1 - i, ⟨by omega, by omega⟩, ?_⟩
        simp only [e3Equiv, Equiv.coe_fn_mk, e3Fun, Sym2.map_mk]
        have h1 : i ≠ 0 := by omega
        have h2 : i ≠ 1 := by omega
        have h3 : i ≠ c - 1 := by omega
        have h4 : i + 1 ≠ 0 := by omega
        have h5 : i + 1 ≠ 1 := by omega
        have h6 : i + 1 ≠ c - 1 := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
        rw [Sym2.eq_swap]
        congr 1
        · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
        · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; right; exact ⟨j, hj, by simp [e3Equiv, e3Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; left; left; left; right; exact ⟨j, by simp [e3Equiv, e3Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf) ↦ s(v1, a0) ∈ E_lg_noLast (k = 0)
      right; left; right
      exact ⟨0, by omega, by simp [e3Equiv, e3Fun, v1, a0, Sym2.map_mk]⟩
    · -- E_lg_noFirst: k=1 gives s(v2, a1) ↦ s(vcm2, acm3); k>=2 gives E_lg_noLast at c-2-k
      by_cases hk1 : k = 1
      · left
        subst hk1
        simp only [e3Equiv, Equiv.coe_fn_mk, e3Fun, vcm2, acm3, Sym2.map_mk]
        have h1 : (2 : ℕ) ≠ 0 := by omega
        have h2 : (2 : ℕ) ≠ 1 := by omega
        have h3 : (2 : ℕ) ≠ c - 1 := by omega
        have h4 : (1 : ℕ) ≠ 0 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        rw [Sym2.eq_swap]
        exact congrArg (fun x => s(V.leaf x, vcm2 hc)) (Fin.ext (by dsimp; omega))
      · right; left; right
        refine ⟨c - 2 - k, by omega, ?_⟩
        simp only [e3Equiv, Equiv.coe_fn_mk, e3Fun, Sym2.map_mk]
        have h1 : k + 1 ≠ 0 := by omega
        have h2 : k + 1 ≠ 1 := by omega
        have h3 : k + 1 ≠ c - 1 := by omega
        have h4 : k ≠ 0 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0)
      right; right; left
      have h1 : c - 1 ≠ 0 := by omega
      have h2 : c - 1 ≠ 1 := by omega
      simp [e3Equiv, e3Fun, vcm1, w0, h1, h2, Sym2.map_mk]
    · -- s(vcm2, pMid) ↦ s(cyc 2, v1) ∈ E_midCyc (i = 1)
      right; left; left; left; left; left
      refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
      simp only [e3Equiv, Equiv.coe_fn_mk, e3Fun, v1, vcm2, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ 1 := by omega
      have h3 : c - 2 ≠ c - 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      rw [Sym2.eq_swap]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, pMid) ↦ s(vcm1, v1) = s(v1, vcm1)
      right; right; right; right
      have h1 : c - 1 ≠ 0 := by omega
      have h2 : c - 1 ≠ 1 := by omega
      simp [e3Equiv, e3Fun, vcm1, v1, h1, h2, Sym2.map_mk, Sym2.eq_swap]
  · intro p hp
    simp only [S_F5, S_F3, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl)
    · -- s(acm3, vcm2) ↦ s(leaf 1, cyc 2) ∈ E_lg_noFirst (k = 1)
      right; left; right
      refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
      simp only [e3Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e3Inv, acm3, vcm2, Sym2.map_mk]
      have h1 : c - 3 ≠ 0 := by omega
      have h2 : c - 2 ≠ 0 := by omega
      have h3 : c - 2 ≠ 1 := by omega
      have h4 : c - 2 ≠ c - 1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      rw [Sym2.eq_swap]
      congr 1
      · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
      · exact congrArg V.leaf (Fin.ext (by dsimp; omega))
    · -- E_midCyc: i=1 gives s(v1, v2) ↦ s(pMid, vcm2); i>=2 gives E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      by_cases hi1 : i = 1
      · right; right; right; left
        subst hi1
        simp only [e3Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e3Inv, vcm2, Sym2.map_mk]
        have h1 : (1 : ℕ) ≠ 0 := by omega
        have h2 : (2 : ℕ) ≠ 0 := by omega
        have h3 : (2 : ℕ) ≠ 1 := by omega
        have h4 : (2 : ℕ) ≠ c - 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        rw [Sym2.eq_swap]
      · right; left; left; left; left; left
        refine ⟨c - 1 - i, ⟨by omega, by omega⟩, ?_⟩
        simp only [e3Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e3Inv, Sym2.map_mk]
        have h1 : i ≠ 0 := by omega
        have h2 : i ≠ 1 := by omega
        have h3 : i ≠ c - 1 := by omega
        have h4 : i + 1 ≠ 0 := by omega
        have h5 : i + 1 ≠ 1 := by omega
        have h6 : i + 1 ≠ c - 1 := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
        rw [Sym2.eq_swap]
        congr 1
        · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
        · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; right; exact ⟨j, hj, by simp [e3Equiv, e3Inv, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; left; left; left; right; exact ⟨j, by simp [e3Equiv, e3Inv, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf) ↦ s(v1, v0) = s(v0, v1)
      left; simp [e3Equiv, e3Inv, v0, v1, Sym2.map_mk, Sym2.eq_swap]
    · -- E_lg_noLast: k=0 gives s(v1, a0) ↦ s(pMid, pLeaf); k>=1 gives E_lg_noFirst at c-2-k
      by_cases hk0 : k = 0
      · right; left; left; right
        subst hk0
        have h1 : (1 : ℕ) ≠ 0 := by omega
        simp [e3Equiv, e3Inv, h1, Sym2.map_mk]
      · right; left; right
        refine ⟨c - 2 - k, ⟨by omega, by omega⟩, ?_⟩
        simp only [e3Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e3Inv, Sym2.map_mk]
        have h1 : k + 1 ≠ 0 := by omega
        have h2 : k + 1 ≠ 1 := by omega
        have h3 : k + 1 ≠ c - 1 := by omega
        simp only [h1, h2, h3, hk0, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0)
      right; right; left
      have h1 : c - 1 ≠ 0 := by omega
      have h2 : c - 1 ≠ 1 := by omega
      simp [e3Equiv, e3Inv, vcm1, w0, h1, h2, Sym2.map_mk]
    · -- s(vcm2, pMid) ↦ s(cyc 2, v1) ∈ E_midCyc (i = 1)
      right; left; left; left; left; left
      refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
      simp only [e3Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e3Inv, v1, vcm2, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ 1 := by omega
      have h3 : c - 2 ≠ c - 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      rw [Sym2.eq_swap]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(v1, vcm1) ↦ s(pMid, vcm1) = s(vcm1, pMid)
      right; right; right; right
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2 : c - 1 ≠ 0 := by omega
      have h3 : c - 1 ≠ 1 := by omega
      simp [e3Equiv, e3Inv, v1, vcm1, h1, h2, h3, Sym2.map_mk, Sym2.eq_swap]

-- Iso 4: Q2 (insert s(v0,a0) S_F5) ≃g P2 (insert s(vcm1,vcm2) S_F4)
def e4Fun {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if h0 : i.val = 0 then .pMid
      else if hm1 : i.val = c - 1 then vcm1 hc
      else .cyc ⟨i.val - 1, by omega⟩
  | .leaf k =>
      if h0 : k.val = 0 then .pLeaf
      else .leaf ⟨k.val - 1, by omega⟩
  | .pMid => vcm2 hc
  | .pLeaf => acm3 hc
  | x => x

def e4Inv {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if hm2 : i.val = c - 2 then .pMid
      else if hm1 : i.val = c - 1 then vcm1 hc
      else .cyc ⟨i.val + 1, by omega⟩
  | .leaf k =>
      if hlast : k.val = c - 3 then .pLeaf
      else .leaf ⟨k.val + 1, by omega⟩
  | .pMid => v0 hc
  | .pLeaf => a0 hc
  | x => x

def e4Equiv {c : ℕ} (hc : 4 ≤ c) : V c ≃ V c where
  toFun := e4Fun hc
  invFun := e4Inv hc
  left_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [e4Fun, e4Inv, v0]
      · by_cases hm1 : i.val = c - 1
        · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [hi]
          have hne : c - 1 ≠ c - 2 := by omega
          have hne0 : c - 1 ≠ 0 := by omega
          simp [e4Fun, e4Inv, hne0, hne, vcm1]
        · have ha : i.val - 1 ≠ c - 2 := by omega
          have hb : i.val - 1 ≠ c - 1 := by omega
          simp [e4Fun, e4Inv, h0, hm1, ha, hb]
          exact Fin.ext (by dsimp; omega)
    | leaf k =>
      by_cases h0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk]; simp [e4Fun, e4Inv, a0]
      · have ha : k.val - 1 ≠ c - 3 := by omega
        simp [e4Fun, e4Inv, h0, ha]
        exact Fin.ext (by dsimp; omega)
    | pMid => simp [e4Fun, e4Inv, vcm2]
    | pLeaf => simp [e4Fun, e4Inv, acm3]
    | comb j => rfl
    | combLeaf j => rfl
  right_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases hm2 : i.val = c - 2
      · have hi : i = ⟨c - 2, by omega⟩ := Fin.ext hm2; rw [hi]; simp [e4Fun, e4Inv, vcm2]
      · by_cases hm1 : i.val = c - 1
        · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [hi]
          have hne : c - 1 ≠ 0 := by omega
          have hne2 : c - 1 ≠ c - 2 := by omega
          simp [e4Fun, e4Inv, hne2, hne, vcm1]
        · have ha : i.val + 1 ≠ 0 := by omega
          have hb : i.val + 1 ≠ c - 1 := by omega
          simp [e4Fun, e4Inv, hm2, hm1, ha, hb]
    | leaf k =>
      by_cases hlast : k.val = c - 3
      · have hk : k = ⟨c - 3, by omega⟩ := Fin.ext hlast; rw [hk]; simp [e4Fun, e4Inv, acm3]
      · have ha : k.val + 1 ≠ 0 := by omega
        simp [e4Fun, e4Inv, hlast, ha]
    | pMid => simp [e4Fun, e4Inv, v0]
    | pLeaf => simp [e4Fun, e4Inv, a0]
    | comb j => rfl
    | combLeaf j => rfl

def iso4_Q2_P2 {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v0 hc, a0 hc) (S_F5 c hc)) ≃g
    SimpleGraph.fromEdgeSet (insert s(vcm1 hc, vcm2 hc) (S_F4 c hc)) := by
  refine isoOfSym2 _ _ (e4Equiv hc) ?_ ?_
  · intro p hp
    simp only [S_F5, S_F4, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl)
    · -- s(v0, a0) ↦ s(pMid, pLeaf)
      right; left; left; right; simp [e4Equiv, e4Fun, v0, a0, Sym2.map_mk]
    · -- E_midCyc: i=1 gives s(v1, v2) ↦ s(v0, v1); i>=2 gives E_midCyc at i-1
      rcases hmid with ⟨i, hi, rfl⟩
      by_cases hi1 : i = 1
      · right; right; right
        subst hi1
        simp only [e4Equiv, Equiv.coe_fn_mk, e4Fun, v0, v1, Sym2.map_mk]
        have h1 : (1 : ℕ) ≠ 0 := by omega
        have h2 : (1 : ℕ) ≠ c - 1 := by omega
        have h3 : (2 : ℕ) ≠ 0 := by omega
        have h4 : (2 : ℕ) ≠ c - 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        rw [Sym2.eq_swap]
      · right; left; left; left; left; left
        refine ⟨i - 1, ⟨by omega, by omega⟩, ?_⟩
        simp only [e4Equiv, Equiv.coe_fn_mk, e4Fun, Sym2.map_mk]
        have h1 : i ≠ 0 := by omega
        have h2 : i ≠ c - 1 := by omega
        have h3 : i + 1 ≠ 0 := by omega
        have h4 : i + 1 ≠ c - 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; right; exact ⟨j, hj, by simp [e4Equiv, e4Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; left; left; left; right; exact ⟨j, by simp [e4Equiv, e4Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf) ↦ s(vcm2, acm3) ∈ E_leavesG (k = c - 3)
      right; left; right
      refine ⟨⟨c - 3, by omega⟩, ?_⟩
      simp only [e4Equiv, Equiv.coe_fn_mk, e4Fun, vcm2, acm3, Sym2.map_mk]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- E_lg_noFirst: s(cyc(k+1), leaf k) (1<=k<c-2) ↦ s(cyc k, leaf(k-1)) ∈ E_leavesG
      right; left; right
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp only [e4Equiv, Equiv.coe_fn_mk, e4Fun, Sym2.map_mk]
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ c - 1 := by omega
      have h3 : k ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0)
      right; right; left
      have h1 : c - 1 ≠ 0 := by omega
      simp [e4Equiv, e4Fun, vcm1, w0, h1, Sym2.map_mk]
    · -- s(vcm2, pMid) ↦ s(cyc(c-3), vcm2) ∈ E_midCyc (i = c - 3)
      right; left; left; left; left; left
      refine ⟨c - 3, ⟨by omega, by omega⟩, ?_⟩
      simp only [e4Equiv, Equiv.coe_fn_mk, e4Fun, vcm2, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ c - 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, pMid) ↦ s(vcm1, vcm2)
      left
      have h1 : c - 1 ≠ 0 := by omega
      simp [e4Equiv, e4Fun, vcm1, vcm2, h1, Sym2.map_mk]
  · intro p hp
    simp only [S_F5, S_F4, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, rfl⟩) | (rfl | rfl)
    · -- s(vcm1, vcm2) ↦ s(vcm1, pMid)
      right; right; right; right
      have h1 : c - 1 ≠ c - 2 := by omega
      simp [e4Equiv, e4Inv, vcm1, vcm2, h1, Sym2.map_mk]
    · -- E_midCyc: i = c-3 gives s(cyc(c-3), vcm2) ↦ s(vcm2, pMid); i < c-3 gives E_midCyc at i+1
      rcases hmid with ⟨i, hi, rfl⟩
      by_cases hlast : i + 1 = c - 2
      · right; right; right; left
        simp only [e4Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e4Inv, vcm2, Sym2.map_mk]
        have h1 : i ≠ c - 2 := by omega
        have h2 : i ≠ c - 1 := by omega
        simp only [h1, h2, hlast, ↓reduceDIte]
      · right; left; left; left; left; left
        refine ⟨i + 1, ⟨by omega, by omega⟩, ?_⟩
        simp only [e4Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e4Inv, Sym2.map_mk]
        have h1 : i ≠ c - 2 := by omega
        have h2 : i ≠ c - 1 := by omega
        have h3 : i + 1 ≠ c - 2 := by omega
        have h4 : i + 1 ≠ c - 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; right; exact ⟨j, hj, by simp [e4Equiv, e4Inv, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; left; left; left; right; exact ⟨j, by simp [e4Equiv, e4Inv, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf) ↦ s(v0, a0)
      left; simp [e4Equiv, e4Inv, v0, a0, Sym2.map_mk]
    · -- E_leavesG: k = c-3 gives s(vcm2, acm3) ↦ s(pMid, pLeaf); k < c-3 gives E_lg_noFirst at k+1
      by_cases hlast : k.val = c - 3
      · right; left; left; right
        have h1 : c - 3 + 1 = c - 2 := by omega
        simp [e4Equiv, e4Inv, hlast, h1, Sym2.map_mk]
      · right; left; right
        refine ⟨k.val + 1, ⟨by omega, by omega⟩, ?_⟩
        simp only [e4Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e4Inv, Sym2.map_mk]
        have h1 : k.val + 1 ≠ c - 2 := by omega
        have h2 : k.val + 1 ≠ c - 1 := by omega
        simp only [h1, h2, hlast, ↓reduceDIte]
    · -- s(vcm1, w0)
      right; right; left
      have h1 : c - 1 ≠ c - 2 := by omega
      simp [e4Equiv, e4Inv, vcm1, w0, h1, Sym2.map_mk]
    · -- s(v1, v0) ↦ s(cyc 2, v1) ∈ E_midCyc (i = 1)
      right; left; left; left; left; left
      refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
      simp only [e4Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e4Inv, v0, v1, Sym2.map_mk]
      have h1 : (1 : ℕ) ≠ c - 2 := by omega
      have h2 : (1 : ℕ) ≠ c - 1 := by omega
      have h3 : (0 : ℕ) ≠ c - 2 := by omega
      have h4 : (0 : ℕ) ≠ c - 1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      rw [Sym2.eq_swap]

-- Iso 5: M (insert s(v1,a0) (insert s(v0,a0) S_F5)) ≃g Mp (insert s(vcm1,v0) (insert s(w0,v0) S_F6))
def e5Fun {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if i.val = 0 then .pLeaf
      else if i.val = c - 1 then v0 hc
      else .cyc i
  | .leaf k =>
      if k.val = 0 then .pMid
      else .leaf ⟨k.val - 1, by omega⟩
  | .pMid => vcm1 hc
  | .pLeaf => acm3 hc
  | x => x

def e5Inv {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if h0 : i.val = 0 then vcm1 hc
      else if hm1 : i.val = c - 1 then .pMid
      else .cyc i
  | .leaf k =>
      if hlast : k.val = c - 3 then .pLeaf
      else .leaf ⟨k.val + 1, by omega⟩
  | .pMid => a0 hc
  | .pLeaf => v0 hc
  | x => x

def e5Equiv {c : ℕ} (hc : 4 ≤ c) : V c ≃ V c where
  toFun := e5Fun hc
  invFun := e5Inv hc
  left_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [e5Fun, e5Inv, v0]
      · by_cases hm1 : i.val = c - 1
        · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [hi]
          have hne0 : c - 1 ≠ 0 := by omega
          simp [e5Fun, e5Inv, hne0, v0, vcm1]
        · simp [e5Fun, e5Inv, h0, hm1]
    | leaf k =>
      by_cases h0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk]; simp [e5Fun, e5Inv, a0]
      · have ha : k.val - 1 ≠ c - 3 := by omega
        simp [e5Fun, e5Inv, h0, ha]
        exact Fin.ext (by dsimp; omega)
    | pMid =>
      have h1 : c - 1 ≠ 0 := by omega
      simp [e5Fun, e5Inv, vcm1, h1]
    | pLeaf => simp [e5Fun, e5Inv, acm3]
    | comb j => rfl
    | combLeaf j => rfl
  right_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]
        have h1 : c - 1 ≠ 0 := by omega
        simp [e5Fun, e5Inv, h1, vcm1, v0]
      · by_cases hm1 : i.val = c - 1
        · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [hi]
          have hne0 : c - 1 ≠ 0 := by omega
          simp [e5Fun, e5Inv, hne0, vcm1]
        · simp [e5Fun, e5Inv, h0, hm1]
    | leaf k =>
      by_cases hlast : k.val = c - 3
      · have hk : k = ⟨c - 3, by omega⟩ := Fin.ext hlast; rw [hk]; simp [e5Fun, e5Inv, acm3]
      · have ha : k.val + 1 ≠ 0 := by omega
        simp [e5Fun, e5Inv, hlast, ha]
    | pMid => simp [e5Fun, e5Inv, a0]
    | pLeaf => simp [e5Fun, e5Inv, v0]
    | comb j => rfl
    | combLeaf j => rfl

def iso5_M_Mp {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v1 hc, a0 hc) (insert s(v0 hc, a0 hc) (S_F5 c hc))) ≃g
    SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v0 hc) (insert s(w0 hc, v0 hc) (S_F6 c hc))) := by
  refine isoOfSym2 _ _ (e5Equiv hc) ?_ ?_
  · intro p hp
    simp only [S_F5, S_F6, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl)
    · -- s(v1, a0) ↦ s(v1, pMid)
      right; right; right; right
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2 : (1 : ℕ) ≠ c - 1 := by omega
      simp [e5Equiv, e5Fun, v1, a0, h1, h2, Sym2.map_mk]
    · -- s(v0, a0) ↦ s(pLeaf, pMid)
      right; right; left; left; right
      simp [e5Equiv, e5Fun, v0, a0, Sym2.map_mk, Sym2.eq_swap]
    · -- E_midCyc (fixed!)
      rcases hmid with ⟨i, hi, rfl⟩
      right; right; left; left; left; left; left
      have h1 : i ≠ 0 := by omega
      have h2 : i ≠ c - 1 := by omega
      have h3 : i + 1 ≠ 0 := by omega
      have h4 : i + 1 ≠ c - 1 := by omega
      exact ⟨i, hi, by simp [e5Equiv, e5Fun, h1, h2, h3, h4, Sym2.map_mk]⟩
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; right; left; left; left; left; right; exact ⟨j, hj, by simp [e5Equiv, e5Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; right; left; left; left; right; exact ⟨j, by simp [e5Equiv, e5Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf) ↦ s(vcm1, acm3) ∈ E_leavesH (k = c - 3)
      right; right; left; right
      refine ⟨⟨c - 3, by omega⟩, ?_⟩
      simp only [e5Equiv, Equiv.coe_fn_mk, e5Fun, vcm1, acm3, Sym2.map_mk]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- E_lg_noFirst: s(cyc(k+1), leaf k) (1<=k<c-2) ↦ s(cyc(k+1), leaf(k-1)) ∈ E_leavesH
      right; right; left; right
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp only [e5Equiv, Equiv.coe_fn_mk, e5Fun, Sym2.map_mk]
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ c - 1 := by omega
      have h3 : k ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0) ↦ s(v0, w0) = s(w0, v0)
      right; left
      have h1 : c - 1 ≠ 0 := by omega
      simp [e5Equiv, e5Fun, vcm1, w0, v0, h1, Sym2.map_mk, Sym2.eq_swap]
    · -- s(vcm2, pMid) ↦ s(vcm2, vcm1)
      right; right; right; left
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ c - 1 := by omega
      simp [e5Equiv, e5Fun, vcm2, vcm1, h1, h2, Sym2.map_mk]
    · -- s(vcm1, pMid) ↦ s(v0, vcm1) = s(vcm1, v0)
      left
      have h1 : c - 1 ≠ 0 := by omega
      simp [e5Equiv, e5Fun, vcm1, v0, h1, Sym2.map_mk, Sym2.eq_swap]
  · intro p hp
    simp only [S_F5, S_F6, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, rfl⟩) | (rfl | rfl)
    · -- s(vcm1, v0) ↦ s(pMid, vcm1) = s(vcm1, pMid)
      right; right; right; right; right
      have h1 : c - 1 ≠ 0 := by omega
      simp [e5Equiv, e5Inv, vcm1, v0, h1, Sym2.map_mk, Sym2.eq_swap]
    · -- s(w0, v0) ↦ s(w0, vcm1) = s(vcm1, w0)
      right; right; right; left
      simp [e5Equiv, e5Inv, w0, v0, vcm1, Sym2.map_mk, Sym2.eq_swap]
    · -- E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      right; right; left; left; left; left; left
      have h1 : i ≠ 0 := by omega
      have h2 : i ≠ c - 1 := by omega
      have h3 : i + 1 ≠ 0 := by omega
      have h4 : i + 1 ≠ c - 1 := by omega
      exact ⟨i, hi, by simp [e5Equiv, e5Inv, h1, h2, h3, h4, Sym2.map_mk]⟩
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; right; left; left; left; left; right; exact ⟨j, hj, by simp [e5Equiv, e5Inv, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; right; left; left; left; right; exact ⟨j, by simp [e5Equiv, e5Inv, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf) ↦ s(a0, v0) = s(v0, a0)
      right; left; simp [e5Equiv, e5Inv, a0, v0, Sym2.map_mk, Sym2.eq_swap]
    · -- E_leavesH: k = c-3 gives s(vcm1, acm3) ↦ s(pMid, pLeaf); k < c-3 gives E_lg_noFirst at k+1
      by_cases hlast : k.val = c - 3
      · right; right; left; left; right
        have h1 : c - 1 ≠ 0 := by omega
        have h2 : c - 3 + 2 = c - 1 := by omega
        simp [e5Equiv, e5Inv, hlast, h2, h1, Sym2.map_mk]
      · right; right; left; right
        refine ⟨k.val + 1, ⟨by omega, by omega⟩, ?_⟩
        simp only [e5Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e5Inv, Sym2.map_mk]
        have h1 : k.val + 2 ≠ 0 := by omega
        have h2 : k.val + 2 ≠ c - 1 := by omega
        simp only [h1, h2, hlast, ↓reduceDIte]
    · -- s(vcm2, vcm1) ↦ s(vcm2, pMid)
      right; right; right; right; left
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ c - 1 := by omega
      have h3 : c - 1 ≠ 0 := by omega
      simp [e5Equiv, e5Inv, vcm2, vcm1, h1, h2, h3, Sym2.map_mk]
    · -- s(v1, pMid) ↦ s(v1, a0)
      left
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2 : (1 : ℕ) ≠ c - 1 := by omega
      simp [e5Equiv, e5Inv, v1, a0, h1, h2, Sym2.map_mk]

-- Iso 6: R1 (insert s(w0,vcm1) S_F6) ≃g TH (insert s(acm3,vcm1) S_F3)  using e2Equiv!
def iso6_R1_TH {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(w0 hc, vcm1 hc) (S_F6 c hc)) ≃g
    SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm1 hc) (S_F3 c hc)) := by
  refine isoOfSym2 _ _ (e2Equiv hc) ?_ ?_
  · intro p hp
    simp only [S_F6, S_F3, E_core, E_leavesH_eq_noLast hc,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl)
    · -- s(w0, vcm1) ↦ s(w0, vcm1) = s(vcm1, w0)
      right; right; left; simp [e2Equiv, e2Fun, w0, vcm1, Sym2.map_mk, Sym2.eq_swap]
    · -- E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      right; left; left; left; left; left
      have h1 : ¬ (i = 0 ∨ i = c - 1) := by omega
      have h2 : i + 1 ≠ c - 1 := by omega
      simpa [e2Equiv, e2Fun, h1, h2, Sym2.map_mk] using midCyc_rev hc i hi
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; right; exact ⟨j, hj, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; left; left; left; right; exact ⟨j, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; left; left; right; simp [e2Equiv, e2Fun, Sym2.map_mk]
    · -- s(acm3, vcm1)
      left; simp [e2Equiv, e2Fun, acm3, vcm1, Sym2.map_mk]
    · -- E_lh_noLast ↦ E_lg_noLast
      right; left; right
      refine ⟨c - 4 - k, by omega, ?_⟩
      simp only [e2Equiv, Equiv.coe_fn_mk, e2Fun, Sym2.map_mk]
      have h1 : ¬ (k + 2 = 0 ∨ k + 2 = c - 1) := by omega
      have h2 : k ≠ c - 3 := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm2, vcm1) ↦ s(v1, vcm1)
      right; right; right; right
      simp only [e2Equiv, Equiv.coe_fn_mk, e2Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : ¬ (c - 2 = 0 ∨ c - 2 = c - 1) := by omega
      simp only [h1, or_true, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(v1, pMid) ↦ s(vcm2, pMid)
      right; right; right; left
      simp only [e2Equiv, Equiv.coe_fn_mk, e2Fun, v1, vcm2, Sym2.map_mk]
      have h1 : ¬ (1 = 0 ∨ 1 = c - 1) := by omega
      simp only [h1, ↓reduceIte]; rfl
  · intro p hp
    simp only [S_F6, S_F3, E_core, E_leavesH_eq_noLast hc,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl)
    · -- s(acm3, vcm1)
      right; left; right; left; simp [e2Equiv, e2Fun, acm3, vcm1, Sym2.map_mk]
    · -- E_midCyc
      rcases hmid with ⟨i, hi, rfl⟩
      right; left; left; left; left; left
      have h1 : ¬ (i = 0 ∨ i = c - 1) := by omega
      have h2 : i + 1 ≠ c - 1 := by omega
      simpa [e2Equiv, e2Fun, h1, h2, Sym2.map_mk] using midCyc_rev hc i hi
    · -- E_combSpine
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; right; exact ⟨j, hj, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- E_combLeaves
      rcases hcl with ⟨j, rfl⟩
      right; left; left; left; right; exact ⟨j, by simp [e2Equiv, e2Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; left; left; right; simp [e2Equiv, e2Fun, Sym2.map_mk]
    · -- E_lg_noLast ↦ E_lh_noLast
      right; left; right; right
      refine ⟨c - 4 - k, by omega, ?_⟩
      simp only [e2Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e2Fun, Sym2.map_mk]
      have h1 : ¬ (k + 1 = 0 ∨ k + 1 = c - 1) := by omega
      have h2 : k ≠ c - 3 := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(vcm1, w0) ↦ s(w0, vcm1)
      left; simp [e2Equiv, e2Fun, w0, vcm1, Sym2.map_mk, Sym2.eq_swap]
    · -- s(vcm2, pMid) ↦ s(v1, pMid)
      right; right; right
      simp only [e2Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e2Fun, v1, vcm2, Sym2.map_mk]
      have h1 : ¬ (c - 2 = 0 ∨ c - 2 = c - 1) := by omega
      simp only [h1, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · -- s(v1, vcm1) ↦ s(vcm2, vcm1)
      right; right; left
      simp only [e2Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e2Fun, v1, vcm1, vcm2, Sym2.map_mk]
      have h1 : ¬ (1 = 0 ∨ 1 = c - 1) := by omega
      simp only [h1, or_true, ↓reduceIte]; rfl

-- Iso 7: R2 (insert s(w0,v0) S_F6) ≃g P3 (insert s(vcm1,.pMid) S_F4)
def e7Fun {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if h0 : i.val = 0 then v0 hc
      else if h1 : i.val = 1 then vcm1 hc
      else .comb ⟨i.val - 2, by omega⟩
  | .leaf k => .combLeaf k
  | .comb j => .cyc ⟨j.val + 1, by omega⟩
  | .combLeaf j => .leaf j
  | x => x

def e7Inv {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i =>
      if h0 : i.val = 0 then v0 hc
      else if hm1 : i.val = c - 1 then v1 hc
      else .comb ⟨i.val - 1, by omega⟩
  | .leaf k => .combLeaf k
  | .comb j => .cyc ⟨j.val + 2, by omega⟩
  | .combLeaf j => .leaf j
  | x => x

def e7Equiv {c : ℕ} (hc : 4 ≤ c) : V c ≃ V c where
  toFun := e7Fun hc
  invFun := e7Inv hc
  left_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [e7Fun, e7Inv, v0]
      · by_cases h1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]
          have hne : c - 1 ≠ 0 := by omega
          simp [e7Fun, e7Inv, hne, vcm1, v1]
        · simp [e7Fun, e7Inv, h0, h1]
          exact Fin.ext (by dsimp; omega)
    | leaf k => rfl
    | comb j =>
      have h1 : j.val + 1 ≠ 0 := by omega
      have h2 : j.val + 1 ≠ c - 1 := by omega
      simp [e7Fun, e7Inv, h1, h2]
    | combLeaf j => rfl
    | pMid => rfl
    | pLeaf => rfl
  right_inv := fun x => by
    cases x with
    | cyc i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [e7Fun, e7Inv, v0]
      · by_cases hm1 : i.val = c - 1
        · have hi : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [hi]
          have hne : (1 : ℕ) ≠ 0 := by omega
          have hne0 : c - 1 ≠ 0 := by omega
          simp [e7Fun, e7Inv, hne0, hne, v1, vcm1]
        · simp [e7Fun, e7Inv, h0, hm1]
          exact Fin.ext (by dsimp; omega)
    | leaf k => rfl
    | comb j =>
      have h1 : j.val + 2 ≠ 0 := by omega
      have h2 : j.val + 2 ≠ 1 := by omega
      simp [e7Fun, e7Inv, h1, h2]
    | combLeaf j => rfl
    | pMid => rfl
    | pLeaf => rfl

def iso7_R2_P3 {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(w0 hc, v0 hc) (S_F6 c hc)) ≃g
    SimpleGraph.fromEdgeSet (insert s(vcm1 hc, .pMid) (S_F4 c hc)) := by
  refine isoOfSym2 _ _ (e7Equiv hc) ?_ ?_
  · intro p hp
    simp only [S_F6, S_F4, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, rfl⟩) | (rfl | rfl)
    · -- s(w0, v0) ↦ s(v1, v0)
      right; right; right; simp [e7Equiv, e7Fun, w0, v0, v1, Sym2.map_mk]
    · -- E_midCyc: i=1 gives s(v1, v2) ↦ s(vcm1, w0); i>=2 gives s(comb(i-2), comb(i-1)) ∈ E_combSpine
      rcases hmid with ⟨i, hi, rfl⟩
      by_cases hi1 : i = 1
      · right; right; left
        subst hi1
        have h1 : (1 : ℕ) ≠ 0 := by omega
        have h2 : (2 : ℕ) ≠ 0 := by omega
        have h3 : (2 : ℕ) ≠ 1 := by omega
        simp [e7Equiv, e7Fun, vcm1, w0, h1, h2, h3, Sym2.map_mk]
      · right; left; left; left; left; right
        refine ⟨i - 2, by omega, ?_⟩
        simp only [e7Equiv, Equiv.coe_fn_mk, e7Fun, Sym2.map_mk]
        have h1 : i ≠ 0 := by omega
        have h2 : i ≠ 1 := by omega
        have h3 : i + 1 ≠ 0 := by omega
        have h4 : i + 1 ≠ 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · -- E_combSpine: s(comb j, comb(j+1)) ↦ s(cyc(j+1), cyc(j+2)) ∈ E_midCyc
      rcases hsp with ⟨j, hj, rfl⟩
      right; left; left; left; left; left
      exact ⟨j + 1, ⟨by omega, by omega⟩, by simp [e7Equiv, e7Fun, Sym2.map_mk]⟩
    · -- E_combLeaves: s(comb j, combLeaf j) ↦ s(cyc(j+1), leaf j) ∈ E_leavesG
      rcases hcl with ⟨j, rfl⟩
      right; left; right
      exact ⟨j, by simp [e7Equiv, e7Fun, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; left; left; right; simp [e7Equiv, e7Fun, Sym2.map_mk]
    · -- E_leavesH: s(cyc(k+2), leaf k) ↦ s(comb k, combLeaf k) ∈ E_combLeaves
      right; left; left; left; right
      refine ⟨k, ?_⟩
      simp only [e7Equiv, Equiv.coe_fn_mk, e7Fun, Sym2.map_mk]
      have h1 : k.val + 2 ≠ 0 := by omega
      have h2 : k.val + 2 ≠ 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg (fun x => s(V.comb x, V.combLeaf k)) (Fin.ext (by dsimp; omega))
    · -- s(vcm2, vcm1) ↦ s(comb(c-4), comb(c-3)) ∈ E_combSpine (j = c - 4)
      right; left; left; left; left; right
      refine ⟨c - 4, by omega, ?_⟩
      simp only [e7Equiv, Equiv.coe_fn_mk, e7Fun, vcm2, vcm1, Sym2.map_mk]
      have h1 : c - 2 ≠ 0 := by omega
      have h2 : c - 2 ≠ 1 := by omega
      have h3 : c - 1 ≠ 0 := by omega
      have h4 : c - 1 ≠ 1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      exact congrArg (fun x => s(V.comb ⟨c - 4, by omega⟩, V.comb x)) (Fin.ext (by dsimp; omega))
    · -- s(v1, pMid) ↦ s(vcm1, pMid)
      left
      have h1 : (1 : ℕ) ≠ 0 := by omega
      simp [e7Equiv, e7Fun, v1, vcm1, h1, Sym2.map_mk]
  · intro p hp
    simp only [S_F6, S_F4, E_core, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((((hmid | hsp) | hcl) | rfl) | ⟨k, rfl⟩) | (rfl | rfl)
    · -- s(vcm1, pMid) ↦ s(v1, pMid)
      right; right; right
      have h1 : c - 1 ≠ 0 := by omega
      simp [e7Equiv, e7Inv, vcm1, v1, h1, Sym2.map_mk]
    · -- E_midCyc: s(cyc i, cyc(i+1)) ↦ s(comb(i-1), comb i) ∈ E_combSpine
      rcases hmid with ⟨i, hi, rfl⟩
      right; left; left; left; left; right
      refine ⟨i - 1, by omega, ?_⟩
      simp only [e7Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e7Inv, Sym2.map_mk]
      have h1 : i ≠ 0 := by omega
      have h2 : i ≠ c - 1 := by omega
      have h3 : i + 1 ≠ 0 := by omega
      have h4 : i + 1 ≠ c - 1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      exact congrArg (fun x => s(V.comb ⟨i - 1, by omega⟩, V.comb x)) (Fin.ext (by dsimp; omega))
    · -- E_combSpine: j = c-4 gives s(comb(c-4), comb(c-3)) ↦ s(vcm2, vcm1); else E_midCyc at j+2
      rcases hsp with ⟨j, hj, rfl⟩
      by_cases hlast : j + 1 = c - 3
      · right; right; left
        simp only [e7Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e7Inv, vcm2, vcm1, Sym2.map_mk]
        congr 1
        · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
        · exact congrArg V.cyc (Fin.ext (by dsimp; omega))
      · right; left; left; left; left; left
        refine ⟨j + 2, ⟨by omega, by omega⟩, ?_⟩
        simp only [e7Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e7Inv, Sym2.map_mk]
    · -- E_combLeaves: s(comb j, combLeaf j) ↦ s(cyc(j+2), leaf j) ∈ E_leavesH
      rcases hcl with ⟨j, rfl⟩
      right; left; right
      exact ⟨j, by simp [e7Equiv, e7Inv, Sym2.map_mk]⟩
    · -- s(pMid, pLeaf)
      right; left; left; right; simp [e7Equiv, e7Inv, Sym2.map_mk]
    · -- E_leavesG: s(cyc(k+1), leaf k) ↦ s(comb k, combLeaf k) ∈ E_combLeaves
      right; left; left; left; right
      refine ⟨k, ?_⟩
      simp only [e7Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, e7Inv, Sym2.map_mk]
      have h1 : k.val + 1 ≠ 0 := by omega
      have h2 : k.val + 1 ≠ c - 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg (fun x => s(V.comb x, V.combLeaf k)) (Fin.ext (by simp))
    · -- s(vcm1, w0) ↦ s(v1, cyc 2) ∈ E_midCyc (i = 1)
      right; left; left; left; left; left
      refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
      have h1 : c - 1 ≠ 0 := by omega
      simp [e7Equiv, e7Inv, vcm1, w0, v1, h1, Sym2.map_mk]
    · -- s(v1, v0) ↦ s(w0, v0)
      left
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2 : (1 : ℕ) ≠ c - 1 := by omega
      simp [e7Equiv, e7Inv, v0, v1, w0, h1, h2, Sym2.map_mk]

lemma Gc_chrom_eq_Hc {c : ℕ} (hc : 4 ≤ c) (q : ℕ) :
    chrom q (Gc c hc) = chrom q (Hc c hc) := by
  -- Distinctness witnesses for the 6 slides
  have hv10 : v1 hc ≠ v0 hc := by intro h; have := congrArg Fin.val (V.cyc.inj h); dsimp [v1, v0] at this; omega
  have hv0m1 : v0 hc ≠ vcm1 hc := by intro h; have := congrArg Fin.val (V.cyc.inj h); dsimp [v0, vcm1] at this; omega
  have hv1m1 : v1 hc ≠ vcm1 hc := by intro h; have := congrArg Fin.val (V.cyc.inj h); dsimp [v1, vcm1] at this; omega
  have hvm10 : vcm1 hc ≠ v0 hc := hv0m1.symm
  have hv01 : v0 hc ≠ v1 hc := hv10.symm
  have hvm11 : vcm1 hc ≠ v1 hc := hv1m1.symm
  have ha3m2 : acm3 hc ≠ vcm2 hc := by simp [acm3, vcm2]
  have hvm2m1 : vcm2 hc ≠ vcm1 hc := by intro h; have := congrArg Fin.val (V.cyc.inj h); dsimp [vcm2, vcm1] at this; omega
  have ha3m1 : acm3 hc ≠ vcm1 hc := by simp [acm3, vcm1]
  have hvm1m2 : vcm1 hc ≠ vcm2 hc := hvm2m1.symm
  have hvm2p : vcm2 hc ≠ V.pMid := by simp [vcm2]
  have hvm1p : vcm1 hc ≠ V.pMid := by simp [vcm1]
  have hv1a0 : v1 hc ≠ a0 hc := by simp [v1, a0]
  have hv0a0 : v0 hc ≠ a0 hc := by simp [v0, a0]
  have hw0m1 : w0 hc ≠ vcm1 hc := by simp [w0, vcm1]
  have hw00 : w0 hc ≠ v0 hc := by simp [w0, v0]
  -- Slide 1 on S_F1: Gc + D2G = AcG + D1G
  have eq1 := chrom_slide_edgeSet q (S_F1 c hc) hv10 hv0m1 hv1m1
  rw [S_Gc_eq_F1 hc] at eq1
  -- Slide 2 on S_F2: Hc + D2H = AcH + D1H
  have eq2 := chrom_slide_edgeSet q (S_F2 c hc) hvm10 hv01 hvm11
  rw [S_Hc_eq_F2 hc] at eq2
  -- Slide 3 on S_F3: D2G + TH = D2Gp + TG
  have eq3 := chrom_slide_edgeSet q (S_F3 c hc) ha3m2 hvm2m1 ha3m1
  rw [S_D2G_eq_F3 hc] at eq3
  -- Slide 4 on S_F4: D1G + P3 = P1 + P2
  have eq4 := chrom_slide_edgeSet q (S_F4 c hc) hvm1m2 hvm2p hvm1p
  rw [S_D1G_eq_F4 hc] at eq4
  -- Slide 5 on S_F5: P1 + Q2 = M + Q1
  have eq5 := chrom_slide_edgeSet q (S_F5 c hc) hv01 hv1a0 hv0a0
  rw [S_P1_eq_F5 hc] at eq5
  -- Slide 6 on S_F6: D1H + R2 = Mp + R1
  have eq6 := chrom_slide_edgeSet q (S_F6 c hc) hw0m1 hvm10 hw00
  rw [S_D1H_eq_F6 hc] at eq6
  -- Substitute the 7 graph isomorphisms
  rw [chrom_congr (iso1_AcG_AcH hc) q] at eq1
  rw [chrom_congr (iso2_D2Gp_D2H hc) q] at eq3
  rw [chrom_congr (iso3_Q1_TG hc) q, chrom_congr (iso4_Q2_P2 hc) q, chrom_congr (iso5_M_Mp hc) q] at eq5
  rw [chrom_congr (iso6_R1_TH hc) q, chrom_congr (iso7_R2_P3 hc) q] at eq6
  -- Name the 13 chromatic polynomials and cancel additively
  set g := chrom q (SimpleGraph.fromEdgeSet (S_Gc c hc))
  set h := chrom q (SimpleGraph.fromEdgeSet (S_Hc c hc))
  set ac := chrom q (SimpleGraph.fromEdgeSet (insert s(v0 hc, v1 hc) (insert s(vcm1 hc, v1 hc) (S_F2 c hc))))
  set d1g := chrom q (SimpleGraph.fromEdgeSet (insert s(v1 hc, v0 hc) (S_F1 c hc)))
  set d2g := chrom q (SimpleGraph.fromEdgeSet (insert s(v1 hc, vcm1 hc) (S_F1 c hc)))
  set d1h := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v0 hc) (S_F2 c hc)))
  set d2h := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v1 hc) (S_F2 c hc)))
  set tg := chrom q (SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm2 hc) (S_F3 c hc)))
  set th := chrom q (SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm1 hc) (S_F3 c hc)))
  set p1 := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm2 hc, .pMid) (insert s(vcm1 hc, .pMid) (S_F4 c hc))))
  set p2 := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, vcm2 hc) (S_F4 c hc)))
  set p3 := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, .pMid) (S_F4 c hc)))
  set mp := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v0 hc) (insert s(w0 hc, v0 hc) (S_F6 c hc))))
  -- eq1: g + d2g = ac + d1g
  -- eq2: h + d2h = ac + d1h
  -- eq3: d2g + th = d2h + tg
  -- eq4: d1g + p3 = p1 + p2
  -- eq5: p1 + p2 = mp + tg
  -- eq6: d1h + p3 = mp + th
  set K := d2g + ac + d1h + d2h + tg + d1g + p3 + p1 + p2 + mp + th
  have hsum : g + K = h + K := by
    calc g + K
        = (g + d2g) + (ac + d1h) + (d2h + tg) + (d1g + p3) + (p1 + p2) + (mp + th) := by ring
      _ = (ac + d1g) + (h + d2h) + (d2g + th) + (p1 + p2) + (mp + tg) + (d1h + p3) := by
            rw [eq1, ← eq2, ← eq3, eq4, eq5, ← eq6]
      _ = h + K := by ring
  exact mvpoly_add_right_cancel hsum

lemma case_girth_ge_four {c : ℕ} (hc : 4 ≤ c) :
    ∃ (n : ℕ) (G H : SimpleGraph (Fin n)),
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth G c ∧
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth H c ∧
      ¬ Nonempty (G ≃g H) ∧
      ∀ q : ℕ, OMA.S_arxiv_2607_09563.chromaticTruncation q G =
        OMA.S_arxiv_2607_09563.chromaticTruncation q H :=
  transport_to_fin (Gc c hc) (Hc c hc)
    ⟨Gc_connected hc, Gc_edgeSet_ncard hc, Gc_girth hc⟩
    ⟨Hc_connected hc, Hc_edgeSet_ncard hc, Hc_girth hc⟩
    (Gc_not_iso_Hc hc)
    (Gc_chrom_eq_Hc hc)

end BinghamUnicyclic

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_09563.main := by
  intro c hc
  by_cases h3 : c = 3
  · subst h3
    exact BinghamUnicyclic.case_girth_three
  · exact BinghamUnicyclic.case_girth_ge_four (by omega)
