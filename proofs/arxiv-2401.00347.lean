import OMAStatements.S_arxiv_2401_00347
namespace OMA.X_arxiv_2401_00347

open OMA.S_arxiv_2401_00347 Finset SimpleGraph
variable {n : ℕ} (G F : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel F.Adj]

def DiameterTwo (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, u = v ∨ G.Adj u v ∨ ∃ x, G.Adj u x ∧ G.Adj x v

def close (F : SimpleGraph (Fin n)) (x a b : Fin n) : Prop :=
  F.Adj x a ∨ F.Adj x b
instance (x a b : Fin n) :
    Decidable (close F x a b) := inferInstanceAs (Decidable (_ ∨ _))

def closeVertices  (a b : Fin n) :
    Finset (Fin n) := univ.filter (fun x => close F x a b)
def pole  (a b : Fin n) : ℕ :=
  (closeVertices F a b).card

def pairs  : Finset (Fin n × Fin n) :=
  univ.filter (fun e => e.1 < e.2 ∧ F.Adj e.1 e.2)
def closeEdges  (x : Fin n) :=
  (pairs F).filter (fun e => close F x e.1 e.2)
def componentEdges     (K : F.ConnectedComponent) : Finset (Fin n × Fin n) := by
  classical
  exact (pairs F).filter (fun e => e.1 ∈ K.supp)

def weight  (a b : Fin n) : ℚ :=
  1 / ((n : ℚ) - pole F a b)
def coBetweenness  (x : Fin n) : ℚ :=
  ∑ e ∈ closeEdges F x, weight F e.1 e.2

lemma sigma_pos     (h : G.Connected) (v w : Fin n) : 0 < sigma G v w := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v w
  exact card_pos.mpr ⟨p, mem_finsetWalkLength_iff.mpr hp⟩

lemma shortest_isPath     {v w : Fin n} {p : G.Walk v w}
    (hp : p ∈ G.finsetWalkLength (G.dist v w) v w) : p.IsPath :=
  p.isPath_of_length_eq_dist (mem_finsetWalkLength_iff.mp hp)


lemma sigma_eq_commonNeighbors {v w : Fin n} (h : G.dist v w = 2) :
    sigma G v w = Fintype.card (G.commonNeighbors v w) := by
  rw [sigma, h, ← card_set_walk_length_eq]
  exact Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors v w)

lemma walk_two_internal {v w x : Fin n} (p : G.Walk v w) (hp : p.length = 2) :
    (x ∈ p.support ∧ x ≠ v ∧ x ≠ w) ↔ p.snd = x := by
  match p, hp with
  | .cons ha (.cons hb .nil), _ =>
    simp only [Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, Walk.snd_cons]
    have := ha.ne; have := hb.ne
    grind

lemma sigmaThrough_eq_of_dist_two {v w x : Fin n} (h : G.dist v w = 2) :
    sigmaThrough G v w x = if G.Adj v x ∧ G.Adj x w then 1 else 0 := by
  classical
  rw [sigmaThrough, h]
  split_ifs with hx
  · let p : G.Walk v w := .cons hx.1 (.cons hx.2 .nil)
    have hs : (G.finsetWalkLength 2 v w).filter
        (fun q => x ∈ q.support ∧ x ≠ v ∧ x ≠ w) = {p} := by
      ext q
      simp only [mem_filter, mem_finsetWalkLength_iff,
        mem_singleton]
      constructor
      · rintro ⟨hq, hi⟩
        have hs := (walk_two_internal G q hq).mp hi
        match q, hq with
        | .cons ha (.cons hb .nil), _ =>
          simp only [Walk.snd_cons] at hs
          subst x
          rfl
      · rintro rfl
        exact ⟨rfl, (walk_two_internal G p rfl).mpr rfl⟩
    rw [hs, card_singleton]
  · refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
    obtain ⟨hp, hi⟩ := mem_filter.mp hp
    have hl := mem_finsetWalkLength_iff.mp hp
    have hs := (walk_two_internal G p hl).mp hi
    have hc := (G.walkLengthTwoEquivCommonNeighbors v w ⟨p, hl⟩).property
    change G.Adj v p.snd ∧ G.Adj w p.snd at hc
    rw [hs] at hc
    exact hx ⟨hc.1, hc.2.symm⟩

lemma sigmaThrough_eq_zero_of_dist_le_one {v w x : Fin n} (h : G.dist v w ≤ 1) :
    sigmaThrough G v w x = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
  obtain ⟨hp, hi⟩ := mem_filter.mp hp
  have hl := mem_finsetWalkLength_iff.mp hp
  rcases p with _ | ⟨ha, _ | ⟨hb, r⟩⟩
  · simp at hi
  · simp at hi; tauto
  · simp at hl; omega

lemma diameterTwo_dist (h : DiameterTwo G) (u v : Fin n) : G.dist u v ≤ 2 := by
  rcases h u v with rfl | hadj | ⟨x, hx, hy⟩
  · simp
  · simp [dist_eq_one_iff_adj.mpr hadj]
  · exact G.dist_le (.cons hx (.cons hy .nil))

lemma internal_count {v w : Fin n} (p : G.Walk v w) (hp : p.IsPath) :
    (univ.filter (fun x => x ∈ p.support ∧ x ≠ v ∧ x ≠ w)).card =
      p.length - 1 := by
  classical
  have hs : univ.filter (fun x => x ∈ p.support ∧ x ≠ v ∧ x ≠ w) =
      (p.support.toFinset.erase v).erase w := by ext x; simp [and_comm, and_left_comm, and_assoc]
  rw [hs]
  by_cases hvw : v = w
  · subst w
    have hz : p.length = 0 := by
      exact Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp)
    have hn : p = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hz)
    subst p
    simp
  · rw [card_erase_of_mem (by simp [Ne.symm hvw, p.end_mem_support]),
      card_erase_of_mem (by simp [p.start_mem_support]),
      List.toFinset_card_of_nodup hp.support_nodup, p.length_support]
    omega

lemma sigmaThrough_sum (_h : G.Connected) (v w : Fin n) :
    ∑ x, sigmaThrough G v w x = (G.dist v w - 1) * sigma G v w := by
  classical
  unfold sigmaThrough
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have hpoint : ∀ p ∈ G.finsetWalkLength (G.dist v w) v w,
      (∑ x : Fin n, if x ∈ p.support ∧ x ≠ v ∧ x ≠ w then 1 else 0) =
        G.dist v w - 1 := by
    intro p hp
    rw [← sum_filter]
    simpa [mem_finsetWalkLength_iff.mp hp] using
      internal_count G p (shortest_isPath G hp)
  rw [sum_congr rfl hpoint]
  simp [sigma, Nat.mul_comm]

lemma total_betweenness (h : G.Connected) :
    ∑ x, betweenness G x =
      ∑ v, ∑ w, if v < w then ((G.dist v w - 1 : ℕ) : ℚ) else 0 := by
  unfold betweenness
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases hvw : v < w
  · simp only [hvw, ite_true]
    rw [← sum_div, ← Nat.cast_sum, sigmaThrough_sum G h, Nat.cast_mul]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast ne_of_gt (sigma_pos G h v w))
  · simp [hvw]

lemma complement_edge_bound (h : G.Connected) :
    ((pairs Gᶜ).card : ℚ) ≤ ∑ x, betweenness G x := by
  rw [total_betweenness G h]
  have hcount : ((pairs Gᶜ).card : ℚ) =
      ∑ v, ∑ w, if v < w ∧ Gᶜ.Adj v w then (1 : ℚ) else 0 := by
    simp only [pairs, card_eq_sum_ones, sum_filter,
      Fintype.sum_prod_type]
    push_cast
    rfl
  rw [hcount]
  refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  by_cases hvw : v < w
  · simp only [hvw, true_and, ite_true]
    split_ifs with ha
    · have hd := h.one_lt_dist_of_ne_of_not_adj hvw.ne ha.2
      exact_mod_cast (by omega : 1 ≤ G.dist v w - 1)
    · positivity
  · simp [hvw]

lemma lowBUG_sparse (h : LowBUG G) : (pairs Gᶜ).card < n := by
  have hb := complement_edge_bound G h.1
  have hs : (∑ x, betweenness G x) < ∑ _x : Fin n, (1 : ℚ) :=
    sum_lt_sum_of_nonempty (univ_nonempty_iff.2 h.1.nonempty) fun x _ => h.2.2 x
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  exact_mod_cast lt_of_le_of_lt hb hs

/-- An internal vertex of a shortest walk cannot have a clique neighbourhood. -/
lemma shortest_no_internal_of_clique (x : Fin n)
    (hc : ∀ u v, G.Adj x u → G.Adj x v → u ≠ v → G.Adj u v)
    {v w : Fin n} (p : G.Walk v w) (hp : p.length = G.dist v w) :
    ¬ (x ∈ p.support ∧ x ≠ v ∧ x ≠ w) := by
  induction p with
  | nil => simp
  | @cons v u w h p ih =>
    intro hx
    have hq : p.length = G.dist u w :=
      length_eq_dist_of_subwalk hp (p.isSubwalk_cons h)
    by_cases hxu : x = u
    · subst x
      cases p with
      | nil => exact hx.2.2 rfl
      | @cons u z w hz r =>
        have hpath := (Walk.cons h (.cons hz r)).isPath_of_length_eq_dist hp
        have hvz : v ≠ z := by
          have hn := hpath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hn
          rintro rfl
          simp at hn
        have hadj := hc v z h.symm hz hvz
        have hshort := G.dist_le (Walk.cons hadj r)
        simp only [Walk.length_cons] at hp hshort
        omega
    · apply ih hq
      exact ⟨by simpa only [Walk.support_cons, List.mem_cons,
        or_iff_right hx.2.1] using hx.1, hxu, hx.2.2⟩

lemma betweenness_zero_of_clique (x : Fin n)
    (hc : ∀ u v, G.Adj x u → G.Adj x v → u ≠ v → G.Adj u v) :
    betweenness G x = 0 := by
  have ht : ∀ v w, sigmaThrough G v w x = 0 := fun v w =>
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨hp, hi⟩ := mem_filter.mp hp
      exact shortest_no_internal_of_clique G x hc p (mem_finsetWalkLength_iff.mp hp) hi)
  simp [betweenness, ht]

lemma lowBUG_complete_of_zero (h : LowBUG G) (x : Fin n)
    (hx : betweenness G x = 0) : G = ⊤ := by
  have hz : ∀ y, betweenness G y = 0 := fun y => (h.2.1 y x).trans hx
  have hb := complement_edge_bound G h.1
  simp only [hz, sum_const_zero] at hb
  have hcard : (pairs Gᶜ).card = 0 := by exact_mod_cast (le_antisymm hb (Nat.cast_nonneg _))
  ext v w
  simp only [top_adj]
  constructor
  · exact fun ha => ha.ne
  · intro hne
    by_contra hna
    have hp : (pairs Gᶜ).Nonempty := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨(v,w), by simp [pairs, hl, compl_adj, hne, hna]⟩
      · exact ⟨(w,v), by simp [pairs, hl, compl_adj, hne.symm,
          show ¬ G.Adj w v from fun hh => hna hh.symm]⟩
    exact (Nat.ne_of_gt (card_pos.mpr hp)) hcard


lemma pairs_card_eq_edgeSet  :
    (pairs F).card = Nat.card F.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, ← F.edgeFinset_card]
  apply card_bij (fun e _ => s(e.1, e.2))
  · intro e he
    simpa using (mem_filter.mp he).2.2
  · intro e he f hf hef
    simp only [pairs, mem_filter] at he hf
    rcases Sym2.eq_iff.mp hef with hh | hh
    · exact Prod.ext hh.1 hh.2
    · grind
  · intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hab : F.Adj a b := by simpa using he
      rcases lt_or_gt_of_ne hab.ne with hl | hl
      exacts [⟨(a,b), by simp [pairs, hl, hab], rfl⟩, ⟨(b,a), by simp [pairs, hl, hab.symm], Sym2.eq_swap⟩]

/-- Keep just edges incident with one of two chosen centres. -/
def centreEdges (F : SimpleGraph (Fin n)) (a b : Fin n) : SimpleGraph (Fin n) where
  Adj u v := F.Adj u v ∧ (u = a ∨ u = b ∨ v = a ∨ v = b)
  symm := ⟨by intro u v h; exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨by intro u h; exact h.1.ne rfl⟩

lemma centreEdges_le (F : SimpleGraph (Fin n)) (a b : Fin n) : centreEdges F a b ≤ F :=
  fun _ _ h => h.1

lemma centreEdges_connected (F : SimpleGraph (Fin n)) (a b : Fin n)
    (hab : F.Adj a b) (hc : ∀ v, v = a ∨ v = b ∨ F.Adj a v ∨ F.Adj b v) :
    (centreEdges F a b).Connected := by
  have : Nonempty (Fin n) := ⟨a⟩
  have hr : (centreEdges F a b).Adj a b := ⟨hab, .inl rfl⟩
  have hra : ∀ v, (centreEdges F a b).Reachable a v := fun v => by
    rcases hc v with rfl | rfl | ha | hb
    · rfl
    · exact hr.reachable
    · exact Adj.reachable (G := centreEdges F a b) ⟨ha, .inl rfl⟩
    · exact hr.reachable.trans (Adj.reachable (G := centreEdges F a b) ⟨hb, by simp⟩)
  exact ⟨fun u v => (hra u).symm.trans (hra v)⟩

lemma lowBUG_diameterTwo     (h : LowBUG G) : DiameterTwo G := by
  classical
  by_contra hnot
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ (a = b ∨ G.Adj a b ∨ ∃ x, G.Adj a x ∧ G.Adj x b) := by
    simpa only [DiameterTwo, not_forall] using hnot
  have hne : a ≠ b := fun he => hab (Or.inl he)
  have hna : ¬G.Adj a b := fun he => hab (Or.inr (Or.inl he))
  have hFab : Gᶜ.Adj a b := ⟨hne, hna⟩
  have hc : ∀ v, v = a ∨ v = b ∨ Gᶜ.Adj a v ∨ Gᶜ.Adj b v := fun v => by
    simp only [compl_adj]
    grind [adj_comm]
  have hDc := centreEdges_connected Gᶜ a b hFab hc
  have hFc : Gᶜ.Connected := hDc.mono (centreEdges_le Gᶜ a b)
  have hsp := lowBUG_sparse G h
  rw [pairs_card_eq_edgeSet] at hsp
  have hlo := hFc.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hlo
  have ht : Gᶜ.IsTree := isTree_iff_connected_and_card.mpr
    ⟨hFc, by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (show Fintype.card Gᶜ.edgeSet + 1 = n by
        rw [Nat.card_eq_fintype_card] at hsp; omega)⟩
  have heq : centreEdges Gᶜ a b = Gᶜ :=
    (isTree_iff_minimal_connected.mp ht).eq_of_le hDc (centreEdges_le Gᶜ a b)
  have hclique : ∀ u v, G.Adj a u → G.Adj a v → u ≠ v → G.Adj u v := by
    intro u v hau hav huv
    by_contra hnv
    have hfuv : Gᶜ.Adj u v := ⟨huv, hnv⟩
    rw [← heq] at hfuv
    rcases hfuv.2 with hua | hub | hva | hvb
    · exact hau.ne hua.symm
    · exact hna (hub ▸ hau)
    · exact hav.ne hva.symm
    · exact hna (hvb ▸ hav)
  have hz := betweenness_zero_of_clique G a hclique
  have htop := lowBUG_complete_of_zero G h a hz
  have : G.Adj a b := by rw [htop]; exact hne
  exact hna this


lemma dist_two_of_diameterTwo (h : DiameterTwo G) {v w : Fin n}
    (hne : v ≠ w) (hna : ¬ G.Adj v w) : G.dist v w = 2 := by
  obtain he | he | ⟨x, hx, hy⟩ := h v w
  · exact (hne he).elim
  · exact (hna he).elim
  · have := (hx.reachable.trans hy.reachable).one_lt_dist_of_ne_of_not_adj hne hna
    have := diameterTwo_dist G h v w
    omega

lemma contribution_diameterTwo (h : DiameterTwo G) {v w : Fin n}
    (hne : v ≠ w) (x : Fin n) :
    (sigmaThrough G v w x : ℚ) / sigma G v w =
      if ¬G.Adj v w ∧ G.Adj v x ∧ G.Adj x w then
        1 / (Fintype.card (G.commonNeighbors v w) : ℚ) else 0 := by
  by_cases ha : G.Adj v w
  · rw [sigmaThrough_eq_zero_of_dist_le_one G
      (by rw [dist_eq_one_iff_adj.mpr ha])]
    simp [ha]
  · have hd := dist_two_of_diameterTwo G h hne ha
    rw [sigmaThrough_eq_of_dist_two G hd, sigma_eq_commonNeighbors G hd]
    by_cases hx : G.Adj v x ∧ G.Adj x w <;> simp [ha, hx]

lemma commonNeighbors_complement {a b : Fin n} (hab : Gᶜ.Adj a b) :
    Fintype.card (G.commonNeighbors a b) = n - pole Gᶜ a b := by
  classical
  have hne : a ≠ b := hab.ne
  have hs : univ.filter (fun x => G.Adj a x ∧ G.Adj b x) =
      univ \ closeVertices Gᶜ a b := by
    ext x
    simp only [mem_filter, mem_univ, true_and,
      mem_sdiff, closeVertices, close, compl_adj]
    have := hab.2
    grind [adj_comm]
  have hcard : Fintype.card (G.commonNeighbors a b) =
      (univ.filter (fun x => G.Adj a x ∧ G.Adj b x)).card := by
    exact Fintype.card_ofFinset _ (by intro x; simp [mem_commonNeighbors])
  rw [hcard, hs, card_sdiff_of_subset (subset_univ _)]
  simp [pole]

lemma pole_lt_of_diameterTwo (h : DiameterTwo G) {a b : Fin n}
    (hab : Gᶜ.Adj a b) : pole Gᶜ a b < n := by
  have hd := dist_two_of_diameterTwo G h hab.ne hab.2
  have hp : 0 < Fintype.card (G.commonNeighbors a b) := by
    rw [← sigma_eq_commonNeighbors G hd]
    apply card_pos.mpr
    obtain ⟨p, hp⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist a b ≠ 0)).exists_walk_length_eq_dist
    exact ⟨p, mem_finsetWalkLength_iff.mpr hp⟩
  rw [commonNeighbors_complement G hab] at hp
  omega

lemma not_close_compl_iff {a b x : Fin n} (hab : Gᶜ.Adj a b) :
    ¬ close Gᶜ x a b ↔ G.Adj a x ∧ G.Adj x b := by
  simp only [close, compl_adj, not_or]
  constructor
  · rintro ⟨ha, hb⟩
    have hxa : x ≠ a := by
      intro hx; subst x
      exact hb ⟨hab.ne, hab.2⟩
    have hxb : x ≠ b := by
      intro hx; subst x
      exact ha ⟨hab.ne.symm, fun h => hab.2 h.symm⟩
    exact ⟨(not_not.mp (fun h => ha ⟨hxa, h⟩)).symm,
      not_not.mp (fun h => hb ⟨hxb, h⟩)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun h => h.2 ha.symm, fun h => h.2 hb⟩

lemma contribution_complement (h : DiameterTwo G) {v w : Fin n}
    (hne : v ≠ w) (x : Fin n) :
    (sigmaThrough G v w x : ℚ) / sigma G v w =
      if Gᶜ.Adj v w ∧ ¬close Gᶜ x v w then weight Gᶜ v w else 0 := by
  rw [contribution_diameterTwo G h hne]
  by_cases ha : Gᶜ.Adj v w
  · have hcard := commonNeighbors_complement G ha
    have hp := pole_lt_of_diameterTwo G h ha
    have hweight : (1 : ℚ) / Fintype.card (G.commonNeighbors v w) = weight Gᶜ v w := by
      rw [hcard, Nat.cast_sub hp.le]
      rfl
    simp only [ha, true_and, not_close_compl_iff G ha, ha.2, not_false_eq_true]
    split_ifs <;> simp_all
  · simp_all

lemma betweenness_eq_nonclose (h : DiameterTwo G) (x : Fin n) :
    betweenness G x = ∑ e ∈ pairs Gᶜ,
      if ¬close Gᶜ x e.1 e.2 then weight Gᶜ e.1 e.2 else 0 := by
  unfold betweenness pairs
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases hvw : v < w
  · simp only [hvw, ite_true, true_and, contribution_complement G h hvw.ne]
    by_cases ha : Gᶜ.Adj v w <;> simp [ha]
  · simp [hvw]

lemma betweenness_eq_total_sub_co (h : DiameterTwo G) (x : Fin n) :
    betweenness G x = (∑ e ∈ pairs Gᶜ, weight Gᶜ e.1 e.2) - coBetweenness Gᶜ x := by
  rw [eq_sub_iff_add_eq, betweenness_eq_nonclose G h, coBetweenness, closeEdges, sum_filter,
    ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by by_cases hc : close Gᶜ x e.1 e.2 <;> simp [hc]

lemma uniform_iff_coUniform (h : DiameterTwo G) :
    (∀ x y, betweenness G x = betweenness G y) ↔
      (∀ x y, coBetweenness Gᶜ x = coBetweenness Gᶜ y) := by
  simp_rw [betweenness_eq_total_sub_co G h, sub_right_inj]


theorem lowBUG_reduction (h : LowBUG G) : ∀ x y, coBetweenness Gᶜ x = coBetweenness Gᶜ y :=
  (uniform_iff_coUniform G (lowBUG_diameterTwo G h)).mp h.2.1


lemma weight_pos (h : DiameterTwo G) {a b : Fin n} (hab : Gᶜ.Adj a b) :
    0 < weight Gᶜ a b := by
  have := pole_lt_of_diameterTwo G h hab
  unfold weight
  simpa using (by exact_mod_cast this : (pole Gᶜ a b : ℚ) < n)

lemma coBetweenness_lt_of_close_ssubset (h : DiameterTwo G) (x y : Fin n)
    (hs : closeEdges Gᶜ x ⊂ closeEdges Gᶜ y) :
    coBetweenness Gᶜ x < coBetweenness Gᶜ y := by
  obtain ⟨e, he, hne⟩ := exists_of_ssubset hs
  have hp : ∀ e ∈ closeEdges Gᶜ y, 0 < weight Gᶜ e.1 e.2 := fun e he =>
    weight_pos G h (mem_filter.mp (mem_filter.mp he).1).2.2
  exact sum_lt_sum_of_subset hs.1 he hne (hp e he) (fun e he _ => (hp e he).le)

lemma lowBUG_close_not_ssubset (h : LowBUG G) (x y : Fin n) :
    ¬ closeEdges Gᶜ x ⊂ closeEdges Gᶜ y := by
  intro hs
  exact (coBetweenness_lt_of_close_ssubset G (lowBUG_diameterTwo G h) x y hs).ne
    (lowBUG_reduction G h x y)


lemma close_of_closeEdges_subset     {x y a b : Fin n} (hs : closeEdges F y ⊆ closeEdges F x)
    (hab : F.Adj a b) (hy : close F y a b) : close F x a b := by
  rcases lt_or_gt_of_ne hab.ne with hl | hl
  · have he : (a,b) ∈ closeEdges F y := by simp [closeEdges, pairs, hl, hab, hy]
    exact (mem_filter.mp (hs he)).2
  · have hy' : close F y b a := hy.symm
    have he : (b,a) ∈ closeEdges F y := by simp [closeEdges, pairs, hl, hab.symm, hy']
    exact (mem_filter.mp (hs he)).2.symm

/-- The leaf argument underlying source Lemma 14, with uniqueness of the
neighbour exposed so no degree convention is hidden. -/
theorem lowBUG_component_of_leaf     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (x y : Fin n)
    (hxK : x ∈ K.supp) (hxy : Gᶜ.Adj x y)
    (hx : ∀ z, Gᶜ.Adj x z → z = y) : ∃ l, StarComponent Gᶜ l K := by
  classical
  have hyK := K.mem_supp_of_adj_mem_supp hxK hxy
  have hsub : closeEdges Gᶜ x ⊆ closeEdges Gᶜ y := by
    intro ab hab
    simp only [closeEdges, pairs, close, mem_filter] at hab ⊢
    have := hx ab.1; have := hx ab.2
    grind [adj_symm]
  have heq : closeEdges Gᶜ x = closeEdges Gᶜ y := by
    by_contra hne
    exact lowBUG_close_not_ssubset G h x y (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hstar : ∀ u v, Gᶜ.Adj y u → Gᶜ.Adj u v → u = y ∨ v = y := fun u v hyu huv =>
    (close_of_closeEdges_subset Gᶜ heq.symm.le huv (.inl hyu)).imp (hx _) (hx _)
  have hreach : ∀ v, Gᶜ.Reachable y v → v = y ∨ Gᶜ.Adj y v := by
    intro v hv
    obtain ⟨p⟩ := hv
    have hwalk : ∀ {u v}, (p : Gᶜ.Walk u v) → (u = y ∨ Gᶜ.Adj y u) →
        v = y ∨ Gᶜ.Adj y v := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u z v huz p ih =>
        intro hu
        apply ih
        rcases hu with rfl | hu
        · exact Or.inr huz
        · rcases hstar u z hu huz with he | he
          · exact (hu.ne he.symm).elim
          · exact Or.inl he
    exact hwalk p (Or.inl rfl)
  have hvertices : ∀ v ∈ K.supp, v = y ∨ Gᶜ.Adj y v := by
    intro v hv
    exact hreach v (K.reachable_of_mem_supp hyK hv)
  have hpos : 0 < K.supp.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact card_pos.mpr ⟨y, Set.mem_toFinset.mpr hyK⟩
  refine ⟨K.supp.ncard - 1, y, hyK, by omega, fun u hu v hv => ⟨fun huv => ⟨huv.ne, ?_⟩, ?_⟩⟩
  · rcases hvertices u hu with he | hyu
    · exact .inl he
    · exact hstar u v hyu huv
  · rintro ⟨huv, rfl | rfl⟩
    · exact (hvertices v hv).resolve_left huv.symm
    · exact ((hvertices u hu).resolve_left huv).symm

lemma isolated_starComponent (F : SimpleGraph (Fin n)) (K : F.ConnectedComponent)
    (x : Fin n) (hxK : x ∈ K.supp) (hx : F.IsIsolated x) : StarComponent F 0 K := by
  have hs : K.supp = {x} := by
    ext v
    refine ⟨fun hv => ?_, fun hv => hv ▸ hxK⟩
    obtain ⟨p⟩ := K.reachable_of_mem_supp hxK hv
    cases p with
    | nil => rfl
    | cons h _ => exact (hx _ h).elim
  refine ⟨x, hxK, by simp [hs], ?_⟩
  simp [hs]

lemma lowBUG_component_of_degree_le_one     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (x : Fin n) (hxK : x ∈ K.supp)
    (hx : Gᶜ.degree x ≤ 1) : ∃ l, StarComponent Gᶜ l K := by
  by_cases hz : Gᶜ.degree x = 0
  · exact ⟨0, isolated_starComponent Gᶜ K x hxK ((Gᶜ.degree_eq_zero x).mp hz)⟩
  · obtain ⟨y, hxy, hy⟩ := degree_eq_one_iff_existsUnique_adj.mp (by omega : Gᶜ.degree x = 1)
    exact lowBUG_component_of_leaf G h K x y hxK hxy hy

lemma exotic_min_degree     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K)
    (v : Fin n) (hv : v ∈ K.supp) : 2 ≤ Gᶜ.degree v := by
  by_contra hh
  exact hk (lowBUG_component_of_degree_le_one G h K v hv (by omega))

lemma lowBUG_exists_degree_le_one     (h : LowBUG G) : ∃ x, Gᶜ.degree x ≤ 1 := by
  classical
  by_contra hn
  have hs : ∑ _x : Fin n, 2 ≤ ∑ x, Gᶜ.degree x :=
    sum_le_sum fun x _ => by push Not at hn; exact hn x
  rw [Gᶜ.sum_degrees_eq_twice_card_edges] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hsp := lowBUG_sparse G h
  rw [pairs_card_eq_edgeSet, Nat.card_eq_fintype_card, ← Gᶜ.edgeFinset_card] at hsp
  omega

lemma lowBUG_exists_starComponent     (h : LowBUG G) : ∃ l, ∃ K : Gᶜ.ConnectedComponent, StarComponent Gᶜ l K := by
  obtain ⟨x, hx⟩ := lowBUG_exists_degree_le_one G h
  obtain ⟨l, hl⟩ := lowBUG_component_of_degree_le_one G h (Gᶜ.connectedComponentMk x) x rfl hx
  exact ⟨l, _, hl⟩


lemma close_component_iff (K : F.ConnectedComponent) {x a b : Fin n}
    (hab : F.Adj a b) (hx : close F x a b) : x ∈ K.supp ↔ a ∈ K.supp := by
  rcases hx with hxa | hxb
  exacts [K.mem_supp_congr_adj hxa, (K.mem_supp_congr_adj hxb).trans (K.mem_supp_congr_adj hab).symm]

lemma weighted_double_count (K : F.ConnectedComponent) (f : Fin n × Fin n → ℚ) :
    ∑ v ∈ K.supp.toFinset, ∑ e ∈ closeEdges F v, f e =
      ∑ e ∈ componentEdges F K, (pole F e.1 e.2 : ℚ) * f e := by
  classical
  simp only [closeEdges, sum_filter]
  rw [sum_comm, componentEdges, sum_filter]
  refine sum_congr rfl fun e he => ?_
  have hadj := (mem_filter.mp he).2.2
  by_cases hk : e.1 ∈ K.supp
  · have hs : K.supp.toFinset.filter (fun v => close F v e.1 e.2) =
        closeVertices F e.1 e.2 := by
      ext v
      simp only [mem_filter, Set.mem_toFinset, closeVertices,
        mem_univ, true_and]
      exact ⟨fun hv => hv.2, fun hv => ⟨(close_component_iff F K hadj hv).mpr hk, hv⟩⟩
    simp only [hk, ite_true]
    rw [← sum_filter, sum_const, hs, nsmul_eq_mul]
    rfl
  · simp only [hk, ite_false]
    refine sum_eq_zero fun v hv => if_neg fun hc => hk ?_
    exact (close_component_iff F K hadj hc).mp (Set.mem_toFinset.mp hv)

lemma close_double_count (K : F.ConnectedComponent) :
    ∑ v ∈ K.supp.toFinset, (closeEdges F v).card =
      ∑ e ∈ componentEdges F K, pole F e.1 e.2 := by
  have hh := weighted_double_count F K (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hh
  exact_mod_cast hh

lemma co_double_count (K : F.ConnectedComponent) :
    ∑ v ∈ K.supp.toFinset, coBetweenness F v =
      ∑ e ∈ componentEdges F K, (pole F e.1 e.2 : ℚ) * weight F e.1 e.2 :=
  weighted_double_count F K (fun e => weight F e.1 e.2)


def orderedPair (a b : Fin n) : Fin n × Fin n := if a < b then (a,b) else (b,a)

lemma star_component_edge_count     (K : F.ConnectedComponent) (l : ℕ) (hs : StarComponent F l K) :
    (componentEdges F K).card = l := by
  classical
  obtain ⟨c, hc, hsize, hform⟩ := hs
  let leaves := K.supp.toFinset.erase c
  have hcard : leaves.card = l := by
    dsimp [leaves]
    rw [card_erase_of_mem (Set.mem_toFinset.mpr hc),
      ← Set.ncard_eq_toFinset_card']
    omega
  have hb : leaves.card = (componentEdges F K).card := by
    apply card_bij (fun b _ => orderedPair c b)
    · intro b hb
      have hbK : b ∈ K.supp := Set.mem_toFinset.mp (mem_erase.mp hb).2
      have hbc : b ≠ c := (mem_erase.mp hb).1
      have hcb : F.Adj c b := (hform c hc b hbK).mpr ⟨Ne.symm hbc, Or.inl rfl⟩
      by_cases hlt : c < b
      · simp only [orderedPair, hlt, ite_true]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt, hcb⟩, hc⟩
      · have hlt' : b < c := lt_of_le_of_ne (le_of_not_gt hlt) hbc
        simp only [orderedPair, hlt, ite_false]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt', hcb.symm⟩, hbK⟩
    · intro b hb d hd he
      have hbc := (mem_erase.mp hb).1
      have hdc := (mem_erase.mp hd).1
      by_cases hcb : c < b <;> by_cases hcd : c < d <;>
        simp_all [orderedPair, Prod.mk.injEq]
    · rintro ⟨a,b⟩ hab
      have hab' := (mem_filter.mp (mem_filter.mp hab).1).2
      have haK := (mem_filter.mp hab).2
      have hbK := K.mem_supp_of_adj_mem_supp haK hab'.2
      rcases (hform a haK b hbK).mp hab'.2 with ⟨hne, ha | hb⟩
      · subst a
        exact ⟨b, mem_erase.mpr ⟨Ne.symm hne, Set.mem_toFinset.mpr hbK⟩,
          by simp [orderedPair, hab'.1]⟩
      · subst b
        refine ⟨a, mem_erase.mpr ⟨hne, Set.mem_toFinset.mpr haK⟩, ?_⟩
        simp [orderedPair, not_lt_of_gt hab'.1]
  omega

lemma star_edge_closeVertices     (K : F.ConnectedComponent) (l : ℕ) (hs : StarComponent F l K)
    {a b : Fin n} (he : (a,b) ∈ componentEdges F K) :
    closeVertices F a b = K.supp.toFinset := by
  classical
  obtain ⟨c, hc, _, hform⟩ := hs
  have hadj := (mem_filter.mp (mem_filter.mp he).1).2.2
  have haK := (mem_filter.mp he).2
  have hbK := K.mem_supp_of_adj_mem_supp haK hadj
  have hcent := ((hform a haK b hbK).mp hadj).2
  ext x
  simp only [closeVertices, mem_filter, mem_univ, true_and, Set.mem_toFinset]
  refine ⟨fun hx => (close_component_iff F K hadj hx).mpr haK, fun hxK => ?_⟩
  have := (hform x hxK c hc).2
  rcases hcent with rfl | rfl <;> by_cases hxc : x = a <;> grind [close, adj_comm]

lemma star_closeEdges     (K : F.ConnectedComponent) (l : ℕ) (hs : StarComponent F l K)
    (v : Fin n) (hv : v ∈ K.supp) : closeEdges F v = componentEdges F K := by
  classical
  ext ab
  refine ⟨fun hab => ?_, fun hab => ?_⟩
  · obtain ⟨he, hc⟩ := mem_filter.mp hab
    exact mem_filter.mpr ⟨he, (close_component_iff F K (mem_filter.mp he).2.2 hc).mp hv⟩
  · have hc : v ∈ closeVertices F ab.1 ab.2 := by
      simpa [star_edge_closeVertices F K l hs hab]
    exact mem_filter.mpr ⟨(mem_filter.mp hab).1, (mem_filter.mp hc).2⟩

lemma star_coBetweenness     (K : F.ConnectedComponent) (l : ℕ) (hs : StarComponent F l K)
    (v : Fin n) (hv : v ∈ K.supp) :
    coBetweenness F v = (l : ℚ) / ((n : ℚ) - l - 1) := by
  classical
  unfold coBetweenness
  rw [star_closeEdges F K l hs v hv]
  have hp : ∀ ab ∈ componentEdges F K, pole F ab.1 ab.2 = l + 1 := by
    intro ab hab
    unfold pole
    rw [star_edge_closeVertices F K l hs hab, ← Set.ncard_eq_toFinset_card']
    exact hs.choose_spec.2.1
  have hw : ∀ ab ∈ componentEdges F K, weight F ab.1 ab.2 = 1 / ((n : ℚ) - l - 1) :=
    fun ab hab => by rw [weight, hp ab hab]; push_cast; ring_nf
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, star_component_edge_count F K l hs]
  simp [div_eq_mul_inv]

lemma component_ncard_le (F : SimpleGraph (Fin n)) (K : F.ConnectedComponent) :
    K.supp.ncard ≤ n := by
  simpa using Set.ncard_le_card K.supp

lemma star_size_lt_of_lowBUG     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (l : ℕ)
    (hs : StarComponent Gᶜ l K) (hn : 1 < n) : l + 1 < n := by
  classical
  by_cases hl : l = 0
  · simpa [hl] using hn
  obtain ⟨ab, hab⟩ : (componentEdges Gᶜ K).Nonempty :=
    card_pos.mp (by rw [star_component_edge_count Gᶜ K l hs]; omega)
  have hp : pole Gᶜ ab.1 ab.2 = l + 1 := by
    unfold pole
    rw [star_edge_closeVertices Gᶜ K l hs hab, ← Set.ncard_eq_toFinset_card']
    exact hs.choose_spec.2.1
  have hd := pole_lt_of_diameterTwo G (lowBUG_diameterTwo G h)
    (mem_filter.mp (mem_filter.mp hab).1).2.2
  omega

lemma lowBUG_star_sizes_equal     (h : LowBUG G) (K L : Gᶜ.ConnectedComponent) (l k : ℕ)
    (hs : StarComponent Gᶜ l K) (ht : StarComponent Gᶜ k L) : l = k := by
  have hln := hs.choose_spec.2.1 ▸ component_ncard_le Gᶜ K
  have hkn := ht.choose_spec.2.1 ▸ component_ncard_le Gᶜ L
  by_cases hn : 1 < n
  · have hlq : (l : ℚ) + 1 < n := by exact_mod_cast star_size_lt_of_lowBUG G h K l hs hn
    have hkq : (k : ℚ) + 1 < n := by exact_mod_cast star_size_lt_of_lowBUG G h L k ht hn
    have heq := lowBUG_reduction G h hs.choose ht.choose
    rw [star_coBetweenness Gᶜ K l hs hs.choose hs.choose_spec.1,
      star_coBetweenness Gᶜ L k ht ht.choose ht.choose_spec.1,
      div_eq_div_iff (by linarith) (by linarith)] at heq
    have hnq : (1 : ℚ) < n := by exact_mod_cast hn
    have : ((l : ℚ) - k) * ((n : ℚ) - 1) = 0 := by linarith
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith))
  · omega

lemma star_component_reduction     (h : LowBUG G) :
    ∃ l, (∃ K, StarComponent Gᶜ l K) ∧
      (∀ K k, StarComponent Gᶜ k K → k = l) ∧
      (∀ K, (∃ v ∈ K.supp, Gᶜ.degree v ≤ 1) → StarComponent Gᶜ l K) := by
  obtain ⟨l, K, hs⟩ := lowBUG_exists_starComponent G h
  have heq : ∀ J k, StarComponent Gᶜ k J → k = l := fun J k hk =>
    lowBUG_star_sizes_equal G h J K k l hk hs
  refine ⟨l, ⟨K, hs⟩, heq, fun J ⟨v, hv, hd⟩ => ?_⟩
  obtain ⟨k, hk⟩ := lowBUG_component_of_degree_le_one G h J v hv hd
  exact heq J k hk ▸ hk

def componentGraph (F : SimpleGraph (Fin n)) (K : F.ConnectedComponent) : SimpleGraph (Fin n) where
  Adj u v := F.Adj u v ∧ u ∈ K.supp
  symm := ⟨by intro u v h; exact ⟨h.1.symm, K.mem_supp_of_adj_mem_supp h.2 h.1⟩⟩
  loopless := ⟨by intro u h; exact h.1.ne rfl⟩

lemma pairs_componentGraph     (K : F.ConnectedComponent) :
    (by classical exact pairs (componentGraph F K)) = componentEdges F K := by
  classical
  ext ab
  simp [pairs, componentEdges, componentGraph, and_assoc]

lemma component_degree_sum     (K : F.ConnectedComponent) :
    ∑ v ∈ K.supp.toFinset, F.degree v = 2 * (componentEdges F K).card := by
  classical
  let H := componentGraph F K
  have hi : ∀ v ∈ K.supp, H.degree v = F.degree v := by
    intro v hv
    change (H.neighborFinset v).card = (F.neighborFinset v).card
    congr 1
    ext w
    simp only [mem_neighborFinset]
    exact and_iff_left hv
  have ho : ∀ v ∉ K.supp, H.degree v = 0 := by
    intro v hv
    apply (H.degree_eq_zero v).mpr
    intro w hw
    exact hv hw.2
  have he : H.edgeFinset.card = (componentEdges F K).card := by
    rw [← pairs_componentGraph F K]
    rw [pairs_card_eq_edgeSet, Nat.card_eq_fintype_card, H.card_edgeSet]
  have hs := H.sum_degrees_eq_twice_card_edges
  rw [he] at hs
  rw [← hs]
  have hset : K.supp.toFinset = univ.filter (fun v => v ∈ K.supp) := by
    ext v; simp
  rw [hset, sum_filter]
  apply sum_congr rfl
  intro v hv
  by_cases hk : v ∈ K.supp
  · simp only [hk, ite_true]
    exact (hi v hk).symm
  · simp only [hk, ite_false]
    exact (ho v hk).symm

lemma component_vertices_sum (F : SimpleGraph (Fin n)) [Fintype F.ConnectedComponent] :
    ∑ K : F.ConnectedComponent, K.supp.ncard = n := by
  classical
  simp_rw [Set.ncard_eq_toFinset_card']
  have hh := sum_card_fiberwise_eq_card_filter
    (univ : Finset (Fin n)) (univ : Finset F.ConnectedComponent) F.connectedComponentMk
  have hset : ∀ K : F.ConnectedComponent,
      (univ.filter (fun v => F.connectedComponentMk v = K)) = K.supp.toFinset := by
    intro K; ext v; simp
  simp_rw [hset] at hh
  simpa using hh

lemma component_edges_sum     [Fintype F.ConnectedComponent] :
    ∑ K : F.ConnectedComponent, (componentEdges F K).card = (pairs F).card := by
  classical
  have hh := sum_card_fiberwise_eq_card_filter (pairs F)
    (univ : Finset F.ConnectedComponent) (fun e => F.connectedComponentMk e.1)
  simpa only [componentEdges, ConnectedComponent.mem_supp_iff,
    mem_univ, filter_true] using hh

lemma nonstar_component_edges_ge_vertices     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K) :
    K.supp.ncard ≤ (componentEdges Gᶜ K).card := by
  classical
  have hs : ∑ _v ∈ K.supp.toFinset, 2 ≤ ∑ v ∈ K.supp.toFinset, Gᶜ.degree v :=
    sum_le_sum fun v hv => exotic_min_degree G h K hk v (Set.mem_toFinset.mp hv)
  rw [component_degree_sum] at hs
  have hcard : K.supp.toFinset.card = K.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  simp only [sum_const, smul_eq_mul, hcard] at hs
  omega

lemma exotic_star_count     (h : LowBUG G) (K : Gᶜ.ConnectedComponent)
    (hk : ¬ ∃ k, StarComponent Gᶜ k K)
    (l : ℕ) (hs : ∃ J, StarComponent Gᶜ l J) :
    K.supp.ncard + ((componentEdges Gᶜ K).card - K.supp.ncard + 1) * (l + 1) ≤ n := by
  classical
  let _ := Fintype.ofFinite Gᶜ.ConnectedComponent
  let U : Finset Gᶜ.ConnectedComponent := univ
  let S := U.filter (fun J => ∃ k, StarComponent Gᶜ k J)
  let T := Sᶜ
  have hK : K ∈ T := by simpa only [T, S, U, mem_compl, mem_filter, mem_univ, true_and] using hk
  have hJ : ∀ J ∈ S, StarComponent Gᶜ l J := fun J hJ => by
    obtain ⟨k, hj⟩ := (mem_filter.mp hJ).2
    obtain ⟨L, hL⟩ := hs
    exact lowBUG_star_sizes_equal G h J L k l hj hL ▸ hj
  have hsV : ∑ J ∈ S, J.supp.ncard = S.card * (l + 1) := by
    rw [sum_congr rfl (fun J hj => (hJ J hj).choose_spec.2.1)]; simp
  have hsE : ∑ J ∈ S, (componentEdges Gᶜ J).card = S.card * l := by
    rw [sum_congr rfl (fun J hj => star_component_edge_count Gᶜ J l (hJ J hj))]; simp
  have hT : ∀ J ∈ T, J.supp.ncard ≤ (componentEdges Gᶜ J).card := fun J hj =>
    nonstar_component_edges_ge_vertices G h J (by simpa [T, S, U] using hj)
  have hV : S.card * (l + 1) + ∑ J ∈ T, J.supp.ncard = n := by
    rw [← hsV]
    have hh := sum_add_sum_compl S (fun J => J.supp.ncard)
    have he : (∑ J ∈ S, J.supp.ncard) + (∑ J ∈ T, J.supp.ncard) =
        ∑ J : Gᶜ.ConnectedComponent, J.supp.ncard := by simpa [T, U] using hh
    rw [he, component_vertices_sum]
  have hE : S.card * l + ∑ J ∈ T, (componentEdges Gᶜ J).card < n := by
    rw [← hsE]
    have hh := sum_add_sum_compl S (fun J => (componentEdges Gᶜ J).card)
    have he : (∑ J ∈ S, (componentEdges Gᶜ J).card) + (∑ J ∈ T, (componentEdges Gᶜ J).card) =
        ∑ J : Gᶜ.ConnectedComponent, (componentEdges Gᶜ J).card := by simpa [T, U] using hh
    rw [he, component_edges_sum]
    exact lowBUG_sparse G h
  have hrest := sum_le_sum (s := T.erase K) (fun J hj => hT J (mem_of_mem_erase hj))
  have hvK : K.supp.ncard ≤ ∑ J ∈ T, J.supp.ncard :=
    single_le_sum (f := fun J : Gᶜ.ConnectedComponent => J.supp.ncard) (fun _ _ => Nat.zero_le _) hK
  have hvsplit := sum_erase_add T (fun J => J.supp.ncard) hK
  have hesplit := sum_erase_add T (fun J => (componentEdges Gᶜ J).card) hK
  have hm := hT K hK
  have hS : (componentEdges Gᶜ K).card - K.supp.ncard + 1 ≤ S.card := by
    simp only [Nat.mul_add, Nat.mul_one] at hV
    omega
  have hmul := Nat.mul_le_mul_right (l + 1) hS
  nlinarith

lemma uniform_component_impossible     (h : LowBUG G) (K : Gᶜ.ConnectedComponent)
    (hk : ¬ ∃ k, StarComponent Gᶜ k K)
    (hc : ∀ v ∈ K.supp, closeEdges Gᶜ v = componentEdges Gᶜ K)
    (hp : ∀ ab ∈ componentEdges Gᶜ K, pole Gᶜ ab.1 ab.2 = K.supp.ncard) : False := by
  classical
  obtain ⟨l, J, hs⟩ := lowBUG_exists_starComponent G h
  have ht : 0 < K.supp.ncard := (Set.ncard_pos (Set.toFinite _)).2 K.nonempty_supp
  have hm := nonstar_component_edges_ge_vertices G h K hk
  have hlo := exotic_star_count G h K hk l ⟨J, hs⟩
  have hln : l + 1 < n := star_size_lt_of_lowBUG G h J l hs (by nlinarith)
  have htn : K.supp.ncard < n := by nlinarith
  obtain ⟨v, hv⟩ := K.nonempty_supp
  have hq := lowBUG_reduction G h v hs.choose
  rw [star_coBetweenness Gᶜ J l hs hs.choose hs.choose_spec.1] at hq
  have hval : coBetweenness Gᶜ v =
      ((componentEdges Gᶜ K).card : ℚ) / ((n : ℚ) - K.supp.ncard) := by
    rw [coBetweenness, hc v hv, sum_congr rfl fun ab hab => by rw [weight, hp ab hab]]
    simp [div_eq_mul_inv]
  rw [hval] at hq
  have htnq : (K.supp.ncard : ℚ) < n := by exact_mod_cast htn
  have hlnq : (l : ℚ) + 1 < n := by exact_mod_cast hln
  have heq := (div_eq_div_iff (by linarith : (n : ℚ) - K.supp.ncard ≠ 0)
    (by linarith : (n : ℚ) - l - 1 ≠ 0)).mp hq
  have hmq : (K.supp.ncard : ℚ) ≤ (componentEdges Gᶜ K).card := by exact_mod_cast hm
  have htq : (0 : ℚ) < K.supp.ncard := by exact_mod_cast ht
  have hlm : l < (componentEdges Gᶜ K).card := by
    by_contra hh
    have hhq : ((componentEdges Gᶜ K).card : ℚ) ≤ l := by exact_mod_cast (Nat.le_of_not_gt hh)
    nlinarith [mul_nonneg (Nat.cast_nonneg l) (sub_nonneg.mpr hmq)]
  have hlmq : (l : ℚ) + 1 ≤ (componentEdges Gᶜ K).card := by exact_mod_cast hlm
  have hd : ((componentEdges Gᶜ K).card : ℚ) - K.supp.ncard =
      ((componentEdges Gᶜ K).card - K.supp.ncard : ℕ) := by rw [Nat.cast_sub hm]
  have hloq : (K.supp.ncard : ℚ) +
      (((componentEdges Gᶜ K).card - K.supp.ncard : ℕ) + 1) * ((l : ℚ) + 1) ≤ n := by
    exact_mod_cast hlo
  nlinarith

lemma closeEdges_eq_of_subset     (h : LowBUG G) {x y : Fin n} (hs : closeEdges Gᶜ x ⊆ closeEdges Gᶜ y) :
    closeEdges Gᶜ x = closeEdges Gᶜ y := by
  by_contra hn
  exact lowBUG_close_not_ssubset G h x y (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hn⟩)

lemma exotic_no_degree_two_triangle     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K)
    (a b c : Fin n) (ha : a ∈ K.supp)
    (hab : Gᶜ.Adj a b) (hbc : Gᶜ.Adj b c) (hca : Gᶜ.Adj c a) :
    Gᶜ.degree a ≠ 2 := by
  classical
  intro hdeg
  have hb := K.mem_supp_of_adj_mem_supp ha hab
  have hc := K.mem_supp_of_adj_mem_supp ha hca.symm
  have hneigh : ∀ z, Gᶜ.Adj a z → z = b ∨ z = c := by
    have hset : {b,c} = Gᶜ.neighborFinset a := eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hab, hca.symm]) (by simp [hdeg, hbc.ne])
    intro z hz
    have h := (mem_neighborFinset _ _ _).2 hz
    rw [← hset] at h
    simpa using h
  have hsub (y z : Fin n) (hay : Gᶜ.Adj a y) (haz : Gᶜ.Adj a z)
      (hyz : Gᶜ.Adj y z) (hn : ∀ w, Gᶜ.Adj a w → w = y ∨ w = z) :
      closeEdges Gᶜ a ⊆ closeEdges Gᶜ y := by
    intro uv huv
    simp only [closeEdges, pairs, close] at huv ⊢
    have := hn uv.1; have := hn uv.2
    grind [adj_symm]
  have heb := closeEdges_eq_of_subset G h (hsub b c hab hca.symm hbc hneigh)
  have hec := closeEdges_eq_of_subset G h (hsub c b hca.symm hab hbc.symm
    (fun z hz => (hneigh z hz).symm))
  have htouch (y : Fin n) (hy : y = b ∨ y = c) {u v : Fin n}
      (hyu : Gᶜ.Adj y u) (huv : Gᶜ.Adj u v) :
      u = b ∨ u = c ∨ v = b ∨ v = c := by
    have heq : closeEdges Gᶜ y = closeEdges Gᶜ a := by
      rcases hy with rfl | rfl; exact heb.symm; exact hec.symm
    rcases close_of_closeEdges_subset Gᶜ heq.le huv (.inl hyu) with hh | hh <;> grind
  have hreach : ∀ v, Gᶜ.Reachable b v →
      v = b ∨ v = c ∨ (Gᶜ.Adj b v ∧ Gᶜ.Adj c v) := by
    intro v hv
    obtain ⟨p⟩ := hv
    have hw : ∀ {u v}, (p : Gᶜ.Walk u v) →
        (u = b ∨ u = c ∨ (Gᶜ.Adj b u ∧ Gᶜ.Adj c u)) →
        v = b ∨ v = c ∨ (Gᶜ.Adj b v ∧ Gᶜ.Adj c v) := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u w v huw p ih =>
        intro hu
        apply ih
        by_cases hwb : w = b
        · exact .inl hwb
        by_cases hwc : w = c
        · exact .inr (.inl hwc)
        have hu' : u = b ∨ u = c := by
          rcases hu with hh | hh | hh
          · grind
          · grind
          · have := htouch b (.inl rfl) hh.1 huw
            grind [hh.1.ne]
        have hwK : w ∈ K.supp := K.mem_supp_of_adj_mem_supp (by rcases hu' with rfl | rfl <;> assumption) huw
        have hdegree := exotic_min_degree G h K hk w hwK
        have hends : ∀ z, Gᶜ.Adj w z → z = b ∨ z = c := fun z hwz => by
          grind [htouch u hu' huw hwz]
        have hset : Gᶜ.neighborFinset w = {b,c} := eq_of_subset_of_card_le
          (fun z hz => by simpa using hends z (by simpa using hz)) (by simpa [hbc.ne] using hdegree)
        have := (mem_neighborFinset _ _ _).1 (hset ▸ mem_insert_self b {c})
        have := (mem_neighborFinset _ _ _).1 (hset ▸ mem_insert_of_mem (mem_singleton_self c))
        exact .inr (.inr ⟨adj_symm _ ‹_›, adj_symm _ ‹_›⟩)
    exact hw p (Or.inl rfl)
  have hverts : ∀ v ∈ K.supp, v = b ∨ v = c ∨ (Gᶜ.Adj b v ∧ Gᶜ.Adj c v) :=
    fun v hv => hreach v (K.reachable_of_mem_supp hb hv)
  have hedges : ∀ {u v}, Gᶜ.Adj u v → u ∈ K.supp →
      u = b ∨ u = c ∨ v = b ∨ v = c := by
    intro u v huv hu
    rcases hverts u hu with hh | hh | hh
    · grind
    · grind
    · exact htouch b (.inl rfl) hh.1 huv
  have hclose : ∀ v ∈ K.supp, ∀ u ∈ K.supp, ∀ w, Gᶜ.Adj u w → close Gᶜ v u w := by
    intro v hv u hu w huw
    rcases hedges huw hu with rfl | rfl | rfl | rfl
    all_goals
      rcases hverts v hv with rfl | rfl | hh <;>
        simp_all [close, adj_comm]
  apply uniform_component_impossible G h K hk
  · intro v hv
    ext uv
    simp only [closeEdges, componentEdges, mem_filter]
    exact ⟨fun he => ⟨he.1, (close_component_iff Gᶜ K (mem_filter.mp he.1).2.2 he.2).mp hv⟩,
      fun he => ⟨he.1, hclose v hv uv.1 he.2 uv.2 (mem_filter.mp he.1).2.2⟩⟩
  · intro uv he
    have he' := mem_filter.mp he
    have hadj := (mem_filter.mp he'.1).2.2
    have hset : closeVertices Gᶜ uv.1 uv.2 = K.supp.toFinset := by
      ext v
      simp only [closeVertices, mem_filter, mem_univ, true_and, Set.mem_toFinset]
      exact ⟨fun hv => (close_component_iff Gᶜ K hadj hv).mpr he'.2,
        fun hv => hclose v hv uv.1 he'.2 uv.2 hadj⟩
    simpa [pole, hset] using (Set.ncard_eq_toFinset_card' K.supp).symm

lemma pairs_incident_sum     (u : Fin n) (f : Fin n → ℕ) :
    ∑ ab ∈ pairs F, ((if ab.1 = u then f ab.2 else 0) +
      (if ab.2 = u then f ab.1 else 0)) = ∑ w ∈ F.neighborFinset u, f w := by
  classical
  rw [sum_add_distrib]
  have hleft : (∑ ab ∈ pairs F, if ab.1 = u then f ab.2 else 0) =
      ∑ w, if u < w ∧ F.Adj u w then f w else 0 := by
    simp only [pairs, sum_filter, Fintype.sum_prod_type]
    have hh : ∀ x w : Fin n,
        (if x < w ∧ F.Adj x w then if x = u then f w else 0 else 0) =
        (if x = u then if x < w ∧ F.Adj x w then f w else 0 else 0) := by
      intro x w; split_ifs <;> rfl
    simp_rw [hh, sum_ite_irrel]
    simp
  have hright : (∑ ab ∈ pairs F, if ab.2 = u then f ab.1 else 0) =
      ∑ w, if w < u ∧ F.Adj u w then f w else 0 := by
    simp only [pairs, sum_filter, Fintype.sum_prod_type]
    have hh : ∀ x w : Fin n,
        (if x < w ∧ F.Adj x w then if w = u then f x else 0 else 0) =
        (if w = u then if x < w ∧ F.Adj x w then f x else 0 else 0) := by
      intro x w; split_ifs <;> rfl
    simp_rw [hh]
    simp [adj_comm]
  rw [hleft, hright, ← sum_add_distrib, show F.neighborFinset u = univ.filter (F.Adj u) by
    ext w; simp, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases ha : F.Adj u w
  · rcases lt_or_gt_of_ne ha.ne with hh | hh <;> simp [ha, hh, not_lt_of_ge hh.le]
  · simp [ha]

lemma close_incidence_double     (v : Fin n) :
    ∑ u ∈ F.neighborFinset v, ∑ w ∈ F.neighborFinset u,
      (if F.Adj v w then 1 else 2) = 2 * (closeEdges F v).card := by
  classical
  simp_rw [← pairs_incident_sum F _ (fun w => if F.Adj v w then 1 else 2)]
  rw [sum_comm]
  have hterm : ∀ ab ∈ pairs F,
      (∑ u ∈ F.neighborFinset v,
        ((if ab.1 = u then (if F.Adj v ab.2 then 1 else 2) else 0) +
        (if ab.2 = u then (if F.Adj v ab.1 then 1 else 2) else 0))) =
        if close F v ab.1 ab.2 then 2 else 0 := by
    intro ab hab
    rw [sum_add_distrib]
    simp only [sum_ite_eq, mem_neighborFinset]
    by_cases ha : F.Adj v ab.1 <;> by_cases hb : F.Adj v ab.2 <;> simp [ha, hb, close]
  rw [sum_congr rfl hterm, closeEdges, card_eq_sum_ones, sum_filter, mul_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> rfl

lemma exotic_degree_close     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K)
    (v : Fin n) (hv : v ∈ K.supp) : 2 * Gᶜ.degree v ≤ (closeEdges Gᶜ v).card := by
  classical
  have hsum : ∀ u ∈ Gᶜ.neighborFinset v,
      4 ≤ ∑ w ∈ Gᶜ.neighborFinset u, (if Gᶜ.Adj v w then 1 else 2) := by
    intro u hu
    have hvu : Gᶜ.Adj v u := by simpa using hu
    have huK := K.mem_supp_of_adj_mem_supp hv hvu
    have hd := exotic_min_degree G h K hk u huK
    by_cases htwo : Gᶜ.degree u = 2
    · rw [sum_congr rfl fun w hw => if_neg fun hvw => exotic_no_degree_two_triangle G h K hk u v w
        huK hvu.symm hvw (by simpa using hw : Gᶜ.Adj u w).symm htwo]
      simp [htwo]
    · have hvN : v ∈ Gᶜ.neighborFinset u := by simpa using hvu.symm
      have hs := sum_erase_add (Gᶜ.neighborFinset u)
        (fun w => if Gᶜ.Adj v w then 1 else 2) hvN
      have hlo : ((Gᶜ.neighborFinset u).erase v).card ≤
          ∑ w ∈ (Gᶜ.neighborFinset u).erase v, (if Gᶜ.Adj v w then 1 else 2) :=
        card_eq_sum_ones _ ▸ sum_le_sum fun _ _ => by split_ifs <;> omega
      have hcard := card_erase_add_one hvN
      rw [card_neighborFinset_eq_degree] at hcard
      simp only [SimpleGraph.irrefl, ite_false] at hs
      omega
  have hh := sum_le_sum hsum
  rw [close_incidence_double] at hh
  simp only [sum_const, smul_eq_mul, card_neighborFinset_eq_degree] at hh
  omega

lemma exotic_pole_four     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K)
    {a b : Fin n} (ha : a ∈ K.supp) (hab : Gᶜ.Adj a b) : 4 ≤ pole Gᶜ a b := by
  classical
  have hb := K.mem_supp_of_adj_mem_supp ha hab
  have hda := exotic_min_degree G h K hk a ha
  have hdb := exotic_min_degree G h K hk b hb
  have hsub : Gᶜ.neighborFinset a ⊆ closeVertices Gᶜ a b := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, Or.inl (by simpa using ((Gᶜ.mem_neighborFinset a z).mp hz).symm)⟩
  have haC : a ∈ closeVertices Gᶜ a b :=
    mem_filter.mpr ⟨mem_univ _, Or.inr hab⟩
  have haN : a ∉ Gᶜ.neighborFinset a := by simp
  have hbound : Gᶜ.degree a + 1 ≤ pole Gᶜ a b := by
    have hh := card_le_card (insert_subset haC hsub)
    simpa [card_insert_of_notMem haN, card_neighborFinset_eq_degree, pole] using hh
  by_contra hh
  have htwo : Gᶜ.degree a = 2 := by omega
  obtain ⟨c, hc, hcb⟩ := exists_mem_ne (by change 1 < Gᶜ.degree a; omega) b
  have hac : Gᶜ.Adj a c := by simpa using hc
  obtain ⟨d, hd, hda'⟩ := exists_mem_ne (by change 1 < Gᶜ.degree b; omega) a
  have hbd : Gᶜ.Adj b d := by simpa using hd
  have hcd : c ≠ d := by
    intro he
    subst d
    exact exotic_no_degree_two_triangle G h K hk a b c ha hab hbd hac.symm htwo
  have hset : ({a,b,c,d} : Finset (Fin n)) ⊆ closeVertices Gᶜ a b := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact haC
    · exact mem_filter.mpr ⟨mem_univ _, Or.inl hab.symm⟩
    · exact mem_filter.mpr ⟨mem_univ _, Or.inl hac.symm⟩
    · exact mem_filter.mpr ⟨mem_univ _, Or.inr hbd.symm⟩
  have hcard := card_le_card hset
  have hfour : ({a,b,c,d} : Finset (Fin n)).card = 4 := by
    simp [hab.ne, hac.ne, hbd.ne, hda'.symm, hcb.symm, hcd]
  rw [hfour] at hcard
  exact hh hcard

lemma closeEdges_subset_component     (K : F.ConnectedComponent) {v : Fin n} (hv : v ∈ K.supp) :
    closeEdges F v ⊆ componentEdges F K := by
  intro e he
  obtain ⟨he, hc⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, (close_component_iff F K (mem_filter.mp he).2.2 hc).mp hv⟩

lemma pole_le_degree_sum  (a b : Fin n) :
    pole F a b ≤ F.degree a + F.degree b := by
  rw [pole, show closeVertices F a b = F.neighborFinset a ∪ F.neighborFinset b by
    ext v; simp [closeVertices, close, F.adj_comm]]
  exact card_union_le _ _

lemma edge_degree_excess_bound     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K)
    {a b : Fin n} (ha : a ∈ K.supp) (hab : Gᶜ.Adj a b) :
    Gᶜ.degree a + Gᶜ.degree b ≤
      2 * ((componentEdges Gᶜ K).card - K.supp.ncard) + 4 := by
  classical
  let V := K.supp.toFinset
  have ha' : a ∈ V := Set.mem_toFinset.mpr ha
  have hb : b ∈ K.supp := K.mem_supp_of_adj_mem_supp ha hab
  have hb' : b ∈ V.erase a := mem_erase.mpr ⟨hab.ne.symm, Set.mem_toFinset.mpr hb⟩
  have hh := sum_le_sum (s := (V.erase a).erase b) fun v hv =>
    exotic_min_degree G h K hk v (by simpa [V] using mem_of_mem_erase (mem_of_mem_erase hv))
  have hs1 := sum_erase_add V (fun v => Gᶜ.degree v) ha'
  have hs2 := sum_erase_add (V.erase a) (fun v => Gᶜ.degree v) hb'
  have hc1 := card_erase_add_one ha'
  have hc2 := card_erase_add_one hb'
  have hs : (∑ v ∈ V, Gᶜ.degree v) = 2 * (componentEdges Gᶜ K).card :=
    component_degree_sum Gᶜ K
  have hc : V.card = K.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hm := nonstar_component_edges_ge_vertices G h K hk
  simp only [sum_const, smul_eq_mul] at hh
  omega

lemma adjacent_close_pair     {v u : Fin n} (hvu : F.Adj v u) :
    ∃ e ∈ closeEdges F v,
      (e.1 = v ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 = v) := by
  rcases lt_or_gt_of_ne hvu.ne with hh | hh
  · refine ⟨(v,u), ?_, Or.inl ⟨rfl,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hh, hvu⟩, Or.inr hvu⟩
  · refine ⟨(u,v), ?_, Or.inr ⟨rfl,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hh, hvu.symm⟩, Or.inl hvu⟩

/-- The degree/excess and maximum-closeness bounds cannot both hold
when a vertex has too few close edges and the maximum exceeds ell+1. -/
theorem small_vertex_bounds_impossible
    (ell e t n : ℚ) (hl : 4 ≤ ell) (ht : 1 ≤ t)
    (he : ell - 3 ≤ 2 * e)
    (hlo : (e + 1) * (ell + 1) + t ≤ n)
    (hhi : 2 * n ≤ ell * ell - ell + 2) : False := by
  have hp := mul_le_mul_of_nonneg_right he (show 0 ≤ ell + 1 by linarith)
  nlinarith

/-- A finite rational remainder identity proving convexity without analysis. -/
theorem reciprocal_variance_identity
    (n x mu : ℚ) (hx : n - x ≠ 0) (hm : n - mu ≠ 0) :
    x / (n - x) - mu / (n - mu) - n / (n - mu)^2 * (x - mu) =
      n * (x - mu)^2 / ((n - x) * (n - mu)^2) := by
  field_simp
  ring

/-- The average-closeness inequality contradicts the global excess bound. -/
theorem average_bounds_impossible
    (ell e t n m C : ℚ)
    (hl : 4 ≤ ell) (he : 0 ≤ e) (hm : 0 < m)
    (hcount : m = t + e)
    (hC : ell + 1 ≤ C) (hCm : C ≤ m)
    (hlo : t + (ell + 1) * e < n)
    (hmaster : (C - ell) * n ≤ C * (1 + ell * e / m)) : False := by
  have hCpos : 0 < C := by linarith
  have hbound : C ≤ m * (C - ell) := by
    nlinarith [mul_nonneg (show 0 ≤ m - 1 by linarith) (show 0 ≤ C - ell - 1 by linarith)]
  have hnpos : 0 < n := by nlinarith [mul_nonneg (show 0 ≤ ell by linarith) he]
  have hmul := mul_le_mul_of_nonneg_left hmaster (le_of_lt hm)
  have heq : m * (C * (1 + ell * e / m)) = C * (m + ell * e) := by
    field_simp
  rw [heq] at hmul
  have hmulC := mul_le_mul_of_nonneg_right hbound hnpos.le
  have hstrict : C * (m + ell * e) < C * n := mul_lt_mul_of_pos_left (by nlinarith) hCpos
  nlinarith

theorem finite_inverse_jensen
    {ι : Type*} (s : Finset ι) (p : ι → ℚ) (n mu : ℚ)
    (hn : 0 ≤ n) (hm : mu < n) (hp : ∀ i ∈ s, p i < n)
    (hcenter : ∑ i ∈ s, (p i - mu) = 0) :
    (s.card : ℚ) * (mu / (n - mu)) ≤ ∑ i ∈ s, p i / (n - p i) := by
  have hpoint : ∀ i ∈ s,
      mu / (n - mu) + n / (n - mu)^2 * (p i - mu) ≤ p i / (n - p i) := fun i hi => by
    have hx : 0 < n - p i := sub_pos.mpr (hp i hi)
    have := reciprocal_variance_identity n (p i) mu hx.ne' (sub_pos.mpr hm).ne'
    have : 0 ≤ n * (p i - mu)^2 / ((n - p i) * (n - mu)^2) := by positivity
    linarith
  simpa only [sum_add_distrib, ← mul_sum, hcenter, mul_zero, add_zero, sum_const,
    nsmul_eq_mul] using sum_le_sum hpoint

theorem reciprocal_equality_forces_poles
    {ι : Type*} (s : Finset ι) (p : ι → ℚ) (n ell : ℚ)
    (hden : 0 < n - ell - 1)
    (hp : ∀ i ∈ s, p i ≤ ell + 1)
    (hcard : (s.card : ℚ) ≤ ell)
    (hsum : ∑ i ∈ s, 1 / (n - p i) = ell / (n - ell - 1)) :
    ∀ i ∈ s, p i = ell + 1 := by
  have hpoint : ∀ i ∈ s, 1 / (n - p i) ≤ 1 / (n - ell - 1) := fun i hi =>
    one_div_le_one_div_of_le hden (by linarith [hp i hi])
  have hb : 0 ≤ 1 / (n - ell - 1) := by positivity
  have hs : (∑ i ∈ s, (1 / (n - ell - 1) - 1 / (n - p i))) ≤ 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum]
    have hmul := mul_le_mul_of_nonneg_right hcard hb
    simpa only [div_eq_mul_inv, one_mul] using sub_nonpos.mpr hmul
  intro i hi
  have hsingle := single_le_sum
    (fun j hj => sub_nonneg.mpr (hpoint j hj)) hi
  have heq : 1 / (n - ell - 1) = 1 / (n - p i) := by
    linarith [hpoint i hi]
  have hpi : n - p i ≠ 0 := ne_of_gt (by linarith [hp i hi])
  have hne := hden.ne'
  field_simp at heq
  linarith

lemma finite_reciprocal_upper
    {ι : Type*} (s : Finset ι) (p : ι → ℕ) (n : ℚ) (K : ℕ)
    (hden : 0 < n - K) (hp : ∀ i ∈ s, p i ≤ K) :
    (∑ i ∈ s, 1 / (n - (p i : ℚ))) ≤ (s.card : ℚ) / (n - K) := by
  calc
    (∑ i ∈ s, 1 / (n - (p i : ℚ))) ≤ ∑ _i ∈ s, 1 / (n - K) := sum_le_sum fun i hi =>
      one_div_le_one_div_of_le hden (by linarith [(by exact_mod_cast hp i hi : (p i : ℚ) ≤ K)])
    _ = (s.card : ℚ) / (n - K) := by simp [div_eq_mul_inv]

theorem low_closeness_impossible
    {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (ell cap D degree : ℕ) (e t n : ℚ)
    (hl : 4 ≤ ell) (ht : 1 ≤ t)
    (hcap : ell < cap) (hDelta : 2 * D ≤ cap)
    (hden : 0 < n - ell - 1)
    (hsmall : s.card ≤ ell) (hdegree : 2 * degree ≤ s.card)
    (hp : ∀ i ∈ s, p i ≤ 2 * D)
    (hpexcess : ∀ i ∈ s, (p i : ℚ) - 4 ≤ 2 * e)
    (hincident : ∃ i ∈ s, p i ≤ degree + D)
    (hlo : (e + 1) * ((ell : ℚ) + 1) + t ≤ n)
    (hhi : ((cap : ℚ) - ell) * n ≤ cap * ((ell : ℚ) + 1) - 4 * ell)
    (hsum : ∑ i ∈ s, 1 / (n - (p i : ℚ)) =
      (ell : ℚ) / (n - ell - 1)) : False := by
  have hlarge : ∃ i ∈ s, ell + 1 ≤ p i := by
    by_contra hnot
    push Not at hnot
    have hupper := finite_reciprocal_upper s p n ell (by linarith) fun i hi => by
      have := hnot i hi; omega
    have hcard : (s.card : ℚ) ≤ ell := by exact_mod_cast hsmall
    have hdiv : (s.card : ℚ) / (n - ell) ≤ (ell : ℚ) / (n - ell) :=
      div_le_div_of_nonneg_right hcard (by linarith)
    have hrec := one_div_lt_one_div_of_lt hden
      (show n - ell - 1 < n - ell by linarith)
    have helpos : (0 : ℚ) < ell := by exact_mod_cast (show 0 < ell by omega)
    have hstrict := mul_lt_mul_of_pos_left hrec helpos
    simp only [div_eq_mul_inv, one_mul] at hupper hdiv hsum hstrict
    linarith
  obtain ⟨i, hi, hip⟩ := hlarge
  have hex : (ell : ℚ) - 3 ≤ 2 * e := by
    have hh : (ell : ℚ) + 1 ≤ p i := by exact_mod_cast hip
    linarith [hpexcess i hi]
  have hc_eq : cap = ell + 1 := by
    by_contra hcnot
    have hc2q : (ell : ℚ) + 2 ≤ cap := by exact_mod_cast (by omega : ell + 2 ≤ cap)
    have hnhi : 2 * n ≤ (ell : ℚ) * ell - ell + 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℚ) ≤ (cap : ℚ) - ell by linarith) hden.le]
    exact small_vertex_bounds_impossible ell e t n (by exact_mod_cast hl) ht hex hlo hnhi
  have hpcap : ∀ i ∈ s, (p i : ℚ) ≤ (ell : ℚ) + 1 := fun i hi => by
    exact_mod_cast (by have := hp i hi; omega : p i ≤ ell + 1)
  have hequality := reciprocal_equality_forces_poles s (fun i => (p i : ℚ)) n ell
    hden hpcap (by exact_mod_cast hsmall) hsum
  obtain ⟨j, hj, hjp⟩ := hincident
  have hj_eq : p j = ell + 1 := by exact_mod_cast hequality j hj
  omega

lemma exotic_co_value     (h : LowBUG G) (l : ℕ) (hs : ∃ J, StarComponent Gᶜ l J) (v : Fin n) :
    coBetweenness Gᶜ v = (l : ℚ) / ((n : ℚ) - l - 1) := by
  obtain ⟨J, hj⟩ := hs
  rw [lowBUG_reduction G h v hj.choose]
  exact star_coBetweenness Gᶜ J l hj hj.choose hj.choose_spec.1

lemma exotic_n_gt_four     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K) : 4 < n := by
  obtain ⟨v, hv⟩ := K.nonempty_supp
  have hd := exotic_min_degree G h K hk v hv
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (Gᶜ.neighborFinset v).card by simp; omega)
  have hvu : Gᶜ.Adj v u := by simpa using hu
  exact lt_of_le_of_lt (exotic_pole_four G h K hk hv hvu)
    (pole_lt_of_diameterTwo G (lowBUG_diameterTwo G h) hvu)

lemma exotic_co_lower     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ l, StarComponent Gᶜ l K)
    (v : Fin n) (hv : v ∈ K.supp) :
    ((closeEdges Gᶜ v).card : ℚ) / ((n : ℚ) - 4) ≤ coBetweenness Gᶜ v := by
  rw [show ((closeEdges Gᶜ v).card : ℚ) / ((n : ℚ) - 4) =
    ∑ _e ∈ closeEdges Gᶜ v, (1 : ℚ) / ((n : ℚ) - 4) by simp [div_eq_mul_inv]]
  refine sum_le_sum fun e he => ?_
  have hadj := (mem_filter.mp (mem_filter.mp he).1).2.2
  have hpq : (4 : ℚ) ≤ pole Gᶜ e.1 e.2 := by
    exact_mod_cast exotic_pole_four G h K hk (mem_filter.mp (closeEdges_subset_component Gᶜ K hv he)).2 hadj
  have hpnq : (pole Gᶜ e.1 e.2 : ℚ) < n := by
    exact_mod_cast pole_lt_of_diameterTwo G (lowBUG_diameterTwo G h) hadj
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma exotic_star_size_ge_four     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ k, StarComponent Gᶜ k K)
    (l : ℕ) (hs : ∃ J, StarComponent Gᶜ l J) : 4 ≤ l := by
  obtain ⟨v, hv⟩ := K.nonempty_supp
  have hn := exotic_n_gt_four G h K hk
  have hnq : (4 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨J, hj⟩ := hs
  have hlnq : (l : ℚ) + 1 < n := by exact_mod_cast star_size_lt_of_lowBUG G h J l hj (by omega)
  have hd := exotic_min_degree G h K hk v hv
  have hc := exotic_degree_close G h K hk v hv
  have hcq : (4 : ℚ) ≤ (closeEdges Gᶜ v).card := by exact_mod_cast (show 4 ≤ (closeEdges Gᶜ v).card by omega)
  have hb := exotic_co_lower G h K hk v hv
  rw [exotic_co_value G h l ⟨J, hj⟩, div_le_div_iff₀ (by linarith) (by linarith)] at hb
  by_contra hh
  have hlq : (l : ℚ) ≤ 3 := by exact_mod_cast (show l ≤ 3 by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hcq) (show (0 : ℚ) ≤ n - l - 1 by linarith),
    mul_nonneg (show (0 : ℚ) ≤ 3 - l by linarith) (show (0 : ℚ) ≤ n - 4 by linarith)]

lemma exotic_max_data     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ k, StarComponent Gᶜ k K)
    (l : ℕ) (hs : ∃ J, StarComponent Gᶜ l J) :
    ∃ cap D : ℕ, l < cap ∧ 2 * D ≤ cap ∧
      (∀ v ∈ K.supp, Gᶜ.degree v ≤ D) ∧
      (((cap : ℚ) - l) * n ≤ (cap : ℚ) * (l + 1) - 4 * l) := by
  classical
  have hne : K.supp.toFinset.Nonempty := by simpa using K.nonempty_supp
  obtain ⟨v, hv, hmax⟩ := exists_max_image K.supp.toFinset (fun v => (closeEdges Gᶜ v).card) hne
  obtain ⟨w, hw, hD⟩ := exists_max_image K.supp.toFinset (fun u => Gᶜ.degree u) hne
  let cap := (closeEdges Gᶜ v).card
  let D := Gᶜ.degree w
  have hvK := Set.mem_toFinset.mp hv
  have hn := exotic_n_gt_four G h K hk
  have hl := exotic_star_size_ge_four G h K hk l hs
  obtain ⟨J, hj⟩ := hs
  have hlnq : (l : ℚ) + 1 < n := by exact_mod_cast star_size_lt_of_lowBUG G h J l hj (by omega)
  have hnq : (4 : ℚ) < n := by exact_mod_cast hn
  have hDelta : 2 * D ≤ cap :=
    (exotic_degree_close G h K hk w (Set.mem_toFinset.mp hw)).trans (hmax w hw)
  have hdegrees : ∀ u ∈ K.supp, Gᶜ.degree u ≤ D := fun u hu => hD u (Set.mem_toFinset.mpr hu)
  have hp : ∀ e ∈ closeEdges Gᶜ v, pole Gᶜ e.1 e.2 ≤ 2 * D := by
    intro e he
    have heK := mem_filter.mp (closeEdges_subset_component Gᶜ K hvK he)
    have := hdegrees e.1 heK.2
    have := hdegrees e.2 (K.mem_supp_of_adj_mem_supp heK.2 (mem_filter.mp heK.1).2.2)
    exact (pole_le_degree_sum Gᶜ _ _).trans (by omega)
  have hcap : l < cap := by
    by_contra hh
    have hcl : cap ≤ l := by omega
    have hu := finite_reciprocal_upper (closeEdges Gᶜ v)
      (fun e => pole Gᶜ e.1 e.2) (n : ℚ) l (by linarith)
      (fun e he => (hp e he).trans (hDelta.trans hcl))
    change coBetweenness Gᶜ v ≤ (cap : ℚ) / ((n : ℚ) - l) at hu
    rw [exotic_co_value G h l ⟨J, hj⟩, div_le_div_iff₀ (by linarith) (by linarith)] at hu
    have hclq : (cap : ℚ) ≤ l := by exact_mod_cast hcl
    have hlq : (4 : ℚ) ≤ l := by exact_mod_cast hl
    nlinarith [mul_nonneg (sub_nonneg.mpr hclq) (show (0 : ℚ) ≤ n - l - 1 by linarith)]
  have he := exotic_co_lower G h K hk v hvK
  rw [exotic_co_value G h l ⟨J, hj⟩, div_le_div_iff₀ (by linarith) (by linarith)] at he
  exact ⟨cap, D, hcap, hDelta, hdegrees, by nlinarith⟩

lemma exotic_closeness_lower     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (hk : ¬ ∃ k, StarComponent Gᶜ k K)
    (l : ℕ) (hs : ∃ J, StarComponent Gᶜ l J) :
    ∀ v ∈ K.supp, l + 1 ≤ (closeEdges Gᶜ v).card := by
  classical
  have hl := exotic_star_size_ge_four G h K hk l hs
  have hn := exotic_n_gt_four G h K hk
  have ht : 0 < K.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr K.nonempty_supp
  have hm := nonstar_component_edges_ge_vertices G h K hk
  have hlo := exotic_star_count G h K hk l hs
  obtain ⟨J, hj⟩ := hs
  have hln := star_size_lt_of_lowBUG G h J l hj (by omega)
  have hlnq : (l : ℚ) + 1 < n := by exact_mod_cast hln
  obtain ⟨cap, D, hcap, hDelta, hdegrees, hhi⟩ := exotic_max_data G h K hk l ⟨J, hj⟩
  intro v hv
  by_contra hh
  have hsmall : (closeEdges Gᶜ v).card ≤ l := by omega
  have hdeg := exotic_degree_close G h K hk v hv
  have heK : ∀ e ∈ closeEdges Gᶜ v, e.1 ∈ K.supp ∧ e.2 ∈ K.supp ∧ Gᶜ.Adj e.1 e.2 := by
    intro e he
    have hh := mem_filter.mp (closeEdges_subset_component Gᶜ K hv he)
    have hadj := (mem_filter.mp hh.1).2.2
    exact ⟨hh.2, K.mem_supp_of_adj_mem_supp hh.2 hadj, hadj⟩
  apply low_closeness_impossible (closeEdges Gᶜ v)
    (fun e => pole Gᶜ e.1 e.2) l cap D (Gᶜ.degree v)
    (((componentEdges Gᶜ K).card - K.supp.ncard : ℕ) : ℚ) (K.supp.ncard : ℚ) (n : ℚ)
    hl (by exact_mod_cast ht) hcap hDelta (by linarith) hsmall hdeg
  · intro e he
    have h1 := hdegrees e.1 (heK e he).1
    have h2 := hdegrees e.2 (heK e he).2.1
    exact (pole_le_degree_sum Gᶜ _ _).trans (by omega)
  · intro e he
    have hpq : (pole Gᶜ e.1 e.2 : ℚ) ≤
        2 * (((componentEdges Gᶜ K).card - K.supp.ncard : ℕ) : ℚ) + 4 := by
      exact_mod_cast (pole_le_degree_sum Gᶜ e.1 e.2).trans
        (edge_degree_excess_bound G h K hk (heK e he).1 (heK e he).2.2)
    linarith
  · have hd := exotic_min_degree G h K hk v hv
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (Gᶜ.neighborFinset v).card by simp; omega)
    have hvu : Gᶜ.Adj v u := by simpa using hu
    have huK := K.mem_supp_of_adj_mem_supp hv hvu
    obtain ⟨e, he, heq⟩ := adjacent_close_pair Gᶜ hvu
    refine ⟨e, he, ?_⟩
    have hp := pole_le_degree_sum Gᶜ e.1 e.2
    have hDu := hdegrees u huK
    rcases heq with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> rw [he1, he2] at hp ⊢ <;> omega
  · exact_mod_cast (by omega : ((componentEdges Gᶜ K).card - K.supp.ncard + 1) * (l + 1) + K.supp.ncard ≤ n)
  · exact hhi
  · exact exotic_co_value G h l ⟨J, hj⟩ v

theorem finite_average_obstruction
    {ι : Type*} (s : Finset ι) (p : ι → ℚ)
    (ell e t n m C : ℚ)
    (hl : 4 ≤ ell) (he : 0 ≤ e) (ht : 0 < t)
    (hm : 0 < m) (hmcard : (s.card : ℚ) = m)
    (hmcount : m = t + e)
    (hC : ell + 1 ≤ C) (hCm : C ≤ m)
    (htn : t < n) (helln : ell + 1 < n)
    (hp : ∀ i ∈ s, p i < n)
    (hsump : ∑ i ∈ s, p i = t * C)
    (hsumf : ∑ i ∈ s, p i / (n - p i) = t * ell / (n - ell - 1))
    (hlo : t + (ell + 1) * e < n) : False := by
  set mu := t * C / m with hmu_def
  have hmne : m ≠ 0 := hm.ne'
  have hmu : mu < n := lt_of_le_of_lt ((div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left hCm ht.le)) htn
  have hj := finite_inverse_jensen s p n mu (by linarith) hmu hp (by
    rw [sum_sub_distrib, hsump, sum_const, nsmul_eq_mul, hmcard, hmu_def]
    field_simp
    ring)
  rw [hmcard, hsumf, show m * (mu / (n - mu)) = (t * C) / (n - mu) by rw [hmu_def]; field_simp,
    div_le_div_iff₀ (sub_pos.mpr hmu) (by linarith)] at hj
  have hcancel : C * (n - ell - 1) ≤ ell * (n - mu) := by
    by_contra hbad
    nlinarith [mul_pos ht (by linarith : 0 < C * (n - ell - 1) - ell * (n - mu))]
  have heqm : ell * mu = C * (ell - ell * e / m) := by
    rw [hmu_def]
    field_simp
    nlinarith [hmcount]
  have hmaster : (C - ell) * n ≤ C * (1 + ell * e / m) := by
    nlinarith [hcancel, heqm]
  exact average_bounds_impossible ell e t n m C hl he hm hmcount hC hCm hlo hmaster

/-- Conditional graph form of the new Jensen/excess obstruction. The component
structure and lower-closeness hypotheses are supplied by the classification module. -/
theorem component_average_obstruction     (h : LowBUG G) (K : Gᶜ.ConnectedComponent) (l : ℕ)
    (hl : 4 ≤ l)
    (ht : 0 < K.supp.ncard) (htn : K.supp.ncard < n)
    (hm : K.supp.ncard ≤ (componentEdges Gᶜ K).card)
    (helln : l + 1 < n)
    (hlo : K.supp.ncard +
      (((componentEdges Gᶜ K).card - K.supp.ncard) + 1) * (l + 1) ≤ n)
    (hc : ∀ v ∈ K.supp, l + 1 ≤ (closeEdges Gᶜ v).card)
    (hq : ∀ v ∈ K.supp, coBetweenness Gᶜ v =
      (l : ℚ) / ((n : ℚ) - l - 1)) : False := by
  classical
  let s := componentEdges Gᶜ K
  let t : ℚ := K.supp.ncard
  let m : ℚ := s.card
  let e : ℚ := m - t
  let C : ℚ := (∑ v ∈ K.supp.toFinset, ((closeEdges Gᶜ v).card : ℚ)) / t
  have htc : (K.supp.toFinset.card : ℚ) = t := by
    dsimp [t]
    rw [Set.ncard_eq_toFinset_card']
  have htq : 0 < t := by dsimp [t]; exact_mod_cast ht
  have hmq : 0 < m := by dsimp [m, s]; exact_mod_cast lt_of_lt_of_le ht hm
  have heq : 0 ≤ e := by
    dsimp [e, m, t, s]
    exact sub_nonneg.mpr (by exact_mod_cast hm)
  have hClow : (l : ℚ) + 1 ≤ C := by
    apply (le_div_iff₀ htq).mpr
    have hh : ∑ _v ∈ K.supp.toFinset, ((l : ℚ) + 1) ≤
        ∑ v ∈ K.supp.toFinset, ((closeEdges Gᶜ v).card : ℚ) :=
      sum_le_sum fun v hv => by exact_mod_cast hc v (Set.mem_toFinset.mp hv)
    simpa only [sum_const, nsmul_eq_mul, htc, mul_comm] using hh
  have hCm : C ≤ m := by
    apply (div_le_iff₀ htq).mpr
    have hh : (∑ v ∈ K.supp.toFinset, ((closeEdges Gᶜ v).card : ℚ)) ≤
        ∑ _v ∈ K.supp.toFinset, m := by
      apply sum_le_sum
      intro v hv
      have hsub : closeEdges Gᶜ v ⊆ s := by
        intro ab hab
        obtain ⟨hab, hclose⟩ := mem_filter.mp hab
        have hadj := (mem_filter.mp hab).2.2
        have hk := (close_component_iff Gᶜ K hadj hclose).mp (Set.mem_toFinset.mp hv)
        exact mem_filter.mpr ⟨hab, hk⟩
      dsimp [m]
      exact_mod_cast card_le_card hsub
    simpa only [sum_const, nsmul_eq_mul, htc, mul_comm] using hh
  have hsump : ∑ ab ∈ s, (pole Gᶜ ab.1 ab.2 : ℚ) = t * C := by
    rw [mul_div_cancel₀ _ htq.ne']
    exact_mod_cast (close_double_count Gᶜ K).symm
  have hsumf : ∑ ab ∈ s, (pole Gᶜ ab.1 ab.2 : ℚ) /
      ((n : ℚ) - pole Gᶜ ab.1 ab.2) = t * l / ((n : ℚ) - l - 1) := by
    have hh' : ∑ v ∈ K.supp.toFinset, coBetweenness Gᶜ v =
        ∑ ab ∈ s, (pole Gᶜ ab.1 ab.2 : ℚ) / ((n : ℚ) - pole Gᶜ ab.1 ab.2) := by
      simpa only [weight, div_eq_mul_inv, one_mul] using co_double_count Gᶜ K
    rw [← hh', sum_congr rfl (fun v hv => hq v (Set.mem_toFinset.mp hv)),
      sum_const, nsmul_eq_mul, htc, mul_div_assoc]
  have hpn : ∀ ab ∈ s, (pole Gᶜ ab.1 ab.2 : ℚ) < n := fun ab hab => by
    exact_mod_cast pole_lt_of_diameterTwo G (lowBUG_diameterTwo G h) (mem_filter.mp (mem_filter.mp hab).1).2.2
  have hloq : t + ((l : ℚ) + 1) * e < n := by
    have hh : t + (e + 1) * ((l : ℚ) + 1) ≤ n := by
      dsimp [t, e, m, s]
      exact_mod_cast hlo
    nlinarith
  apply finite_average_obstruction s (fun ab => (pole Gᶜ ab.1 ab.2 : ℚ))
    l e t n m C (by exact_mod_cast hl) heq htq hmq rfl (by dsimp [e]; ring)
    hClow hCm (by dsimp [t]; exact_mod_cast htn) (by exact_mod_cast helln) hpn hsump hsumf hloq

theorem lowBUG_complement_equal_stars (h : LowBUG G) : EqualStarUnion Gᶜ := by
  classical
  obtain ⟨l, hs, heq, -⟩ := star_component_reduction G h
  by_contra hn
  obtain ⟨K, hk⟩ : ∃ K : Gᶜ.ConnectedComponent, ¬ ∃ k, StarComponent Gᶜ k K := by
    by_contra hh
    push Not at hh
    exact hn ⟨l, fun K => by obtain ⟨k, hk⟩ := hh K; exact heq K k hk ▸ hk⟩
  have hl := exotic_star_size_ge_four G h K hk l hs
  have ht : 0 < K.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr K.nonempty_supp
  have hm := nonstar_component_edges_ge_vertices G h K hk
  have hlo := exotic_star_count G h K hk l hs
  have htn : K.supp.ncard < n := by nlinarith
  obtain ⟨J, hj⟩ := hs
  exact component_average_obstruction G h K l hl ht htn hm
    (star_size_lt_of_lowBUG G h J l hj (by omega)) hlo
    (exotic_closeness_lower G h K hk l ⟨J, hj⟩) fun v _ => exotic_co_value G h l ⟨J, hj⟩ v

end OMA.X_arxiv_2401_00347

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00347.main := by
  intro n G _inst h
  exact OMA.X_arxiv_2401_00347.lowBUG_complement_equal_stars G h
