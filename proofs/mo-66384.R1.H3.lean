import OMAReductions.R_mo_66384_R1

-- Step mo-66384.R1.H3: the lemma thirteen_edges below is taken verbatim from the merged parent proof
-- proofs/mo-66384.lean (credit: @Oceanswave, as stated in its header); unused parts dropped.

/-!
# Minimum-edge diameter-two graphs

Credit: @Oceanswave

Binary edge encodings exhaust all finite graphs. A primitive-recursive
test recognizes feasible codes and compares their degree sums, giving a
computable minimum finder for every order and degree bound. Explicit
graphs realize all thirteen tabulated counts. Radius-two neighborhood
covers, handshaking, and a degree second-moment bound certify optimality
at ten orders. Intersecting pairs of neighbors force the nine-vertex
lower bound. Incidence counts between the degree-three and degree-four
vertices and the structure of their radius-two neighborhoods give the
remaining bounds at orders twelve and thirteen.
-/
namespace DiameterTwoMinimum
open OMA.S_mo_66384
open Finset
lemma degree_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (G.neighborSet u).ncard = G.degree u := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

lemma edge_double {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ u, G.degree u = 2 * G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  exact G.sum_degrees_eq_twice_card_edges

lemma ball_bound {n D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (v : Fin n) :
    n ≤ (∑ w ∈ G.neighborFinset v, G.degree w) + 1 := by
  let block (w : Fin n) := insert w ((G.neighborFinset w).erase v)
  let cover := (G.neighborFinset v).biUnion block
  have hall : univ ⊆ insert v cover := by
    intro x _
    by_cases hx : x = v
    · simp [hx]
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    rcases h.2.1 v x with he | he | ⟨w,hw,hwx⟩
    · exact (hx he.symm).elim
    · exact ⟨x, (G.mem_neighborFinset _ _).mpr he, mem_insert_self _ _⟩
    · exact ⟨w, (G.mem_neighborFinset _ _).mpr hw, mem_insert_of_mem <|
        mem_erase.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr hwx⟩⟩
  have hb (w : Fin n) (hw : w ∈ G.neighborFinset v) : (block w).card ≤ G.degree w := by
    have hv : v ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp hw).symm
    have := card_insert_le w ((G.neighborFinset w).erase v)
    have := Finset.card_erase_add_one hv
    change (insert w ((G.neighborFinset w).erase v)).card ≤ (G.neighborFinset w).card
    omega
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ ≤ (insert v cover).card := card_le_card hall
    _ ≤ cover.card + 1 := card_insert_le _ _
    _ ≤ (∑ w ∈ G.neighborFinset v, (block w).card) + 1 :=
      Nat.add_le_add_right card_biUnion_le 1
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum hb) 1

lemma local_lower {n D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (v : Fin n) : n ≤ G.degree v * D + 1 := by
  apply (ball_bound h v).trans
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _w ∈ G.neighborFinset v, D := sum_le_sum fun w _ => by
      simpa only [degree_ncard] using h.1 w
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, SimpleGraph.card_neighborFinset_eq_degree]

lemma saturated {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (h : qualifies 4 G) {v : Fin 13} (hv : G.degree v = 3) :
    (∀ a, G.Adj v a → G.degree a = 4) ∧
    ∀ a b x, G.Adj v a → G.Adj v b → x ≠ v →
      (x=a ∨ G.Adj a x) → (x=b ∨ G.Adj b x) → a=b := by
  let step (a : Fin 13) := insert a ((G.neighborFinset a).erase v)
  let P : Finset (Σ _a : Fin 13, Fin 13) := (G.neighborFinset v).sigma step
  let last := fun p : (Σ _a : Fin 13, Fin 13) => p.2
  have hdeg (a : Fin 13) : G.degree a ≤ 4 := by simpa only [degree_ncard] using h.1 a
  have bound : (∑ a ∈ G.neighborFinset v, G.degree a) ≤ 12 := calc
    _ ≤ ∑ _a ∈ G.neighborFinset v, 4 := sum_le_sum fun a _ => hdeg a
    _ = 12 := by simp [hv]
  have hP : P.card ≤ 12 := by
    rw [show P.card = ∑ a ∈ G.neighborFinset v, (step a).card from card_sigma ..]
    apply le_trans (sum_le_sum ?_) bound
    intro a ha
    have av := (G.mem_neighborFinset a v).mpr ((G.mem_neighborFinset v a).mp ha).symm
    exact (card_insert_le _ _).trans_eq (card_erase_add_one av)
  have visit {x a : Fin 13} (va : G.Adj v a) (hx : x ≠ v) (ha : x=a ∨ G.Adj a x) :
      (⟨a,x⟩ : Σ _a : Fin 13, Fin 13) ∈ P := by
    refine mem_sigma.mpr ⟨(G.mem_neighborFinset ..).mpr va,?_⟩
    rcases ha with rfl|ha
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hx,(G.mem_neighborFinset ..).mpr ha⟩)
  have cover : (univ.erase v) ⊆ P.image last := by
    intro x hx
    have ne := (mem_erase.mp hx).1
    rcases h.2.1 v x with he | ha | ⟨w,hw,hwx⟩
    · exact (ne he.symm).elim
    · exact mem_image.mpr ⟨⟨x,x⟩,visit ha ne (Or.inl rfl),rfl⟩
    · exact mem_image.mpr ⟨⟨w,x⟩,visit hw ne (Or.inr hwx),rfl⟩
  have lower : 12 ≤ (P.image last).card := by simpa using card_le_card cover
  have inj : Set.InjOn last (P : Set (Σ _a : Fin 13, Fin 13)) :=
    injOn_of_card_image_eq (le_antisymm card_image_le (by omega))
  constructor
  · intro a ha
    by_contra he
    have less : G.degree a < 4 := lt_of_le_of_ne (hdeg a) he
    have hs := sum_lt_sum (s := G.neighborFinset v) (g := fun _ => 4)
      (fun w _ => hdeg w) ⟨a,(G.mem_neighborFinset ..).mpr ha,less⟩
    simp only [sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,hv,Nat.cast_id] at hs
    have hh := ball_bound h v
    omega
  · intro a b x ha hb hx hax hbx
    exact congrArg Sigma.fst (inj (visit ha hx hax) (visit hb hx hbx) rfl)

lemma incidence {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) :
    (∑ x ∈ S, ((G.neighborFinset x) ∩ T).card) =
      ∑ y ∈ T, ((G.neighborFinset y) ∩ S).card := by
  have each (x : Fin n) (U : Finset (Fin n)) :
      ((G.neighborFinset x) ∩ U).card = ∑ y ∈ U, if G.Adj x y then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y
    simp [and_comm]
  simp_rw [each]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

lemma neighbor_budget {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj] (h : qualifies 4 G)
    (H L : Finset (Fin 13)) (high : ∀ v, v ∈ H ↔ G.degree v = 4)
    (low : ∀ v, v ∈ L ↔ G.degree v = 3) (u : Fin 13) (hu : u ∈ H) :
    4 + ((G.neighborFinset u) ∩ L).card ≤ H.card - 1 := by
  classical
  let N := G.neighborFinset u
  let B (w : Fin 13) := if w ∈ H then {w} else (G.neighborFinset w).erase u
  have low_of_not {w : Fin 13} (hw : w ∉ H) : G.degree w = 3 := by
    have b := local_lower h w
    have d := h.1 w
    rw [degree_ncard] at d
    have ne := mt (high w).mpr hw
    omega
  have same {w z x : Fin 13} (hw : w ∈ N) (hz : z ∈ N) (wx : x ∈ B w) (zx : x ∈ B z) :
      w=z := by
    have uw := (G.mem_neighborFinset ..).mp hw
    have uz := (G.mem_neighborFinset ..).mp hz
    by_cases wh : w ∈ H <;> by_cases zh : z ∈ H
    · simpa [B,wh,zh] using (show x=w from by simpa [B,wh] using wx).symm.trans
        (show x=z from by simpa [B,zh] using zx)
    · have r : x=w := by simpa [B,wh] using wx
      subst x
      have wz := mem_erase.mp (show w ∈ (G.neighborFinset z).erase u by simpa [B,zh] using zx)
      have zw := (G.mem_neighborFinset ..).mp wz.2
      have eq := (saturated h (low_of_not zh)).2 u w w uz.symm zw zw.ne.symm (Or.inr uw) (Or.inl rfl)
      exact (wz.1 eq.symm).elim
    · have r : x=z := by simpa [B,zh] using zx
      subst x
      have zmem := mem_erase.mp (show z ∈ (G.neighborFinset w).erase u by simpa [B,wh] using wx)
      have wz := (G.mem_neighborFinset ..).mp zmem.2
      have eq := (saturated h (low_of_not wh)).2 u z z uw.symm wz wz.ne.symm (Or.inr uz) (Or.inl rfl)
      exact (zmem.1 eq.symm).elim
    · have xw := mem_erase.mp (show x ∈ (G.neighborFinset w).erase u by simpa [B,wh] using wx)
      have xz := mem_erase.mp (show x ∈ (G.neighborFinset z).erase u by simpa [B,zh] using zx)
      have aw := (G.mem_neighborFinset ..).mp xw.2
      have az := (G.mem_neighborFinset ..).mp xz.2
      by_contra ne
      have eq := (saturated h (low_of_not wh)).2 u x z uw.symm aw (Ne.symm ne) (Or.inr uz) (Or.inr az.symm)
      exact xw.1 eq.symm
  have dis : (N : Set (Fin 13)).PairwiseDisjoint B := by
    intro w hw z hz ne
    exact disjoint_left.mpr fun _ h1 h2 => ne (same hw hz h1 h2)
  have contained : N.biUnion B ⊆ H.erase u := by
    intro x hx
    obtain ⟨w,hw,wx⟩ := mem_biUnion.mp hx
    by_cases wh : w ∈ H
    · have eq : x=w := by simpa [B,wh] using wx
      subst x
      exact mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp hw).ne.symm,wh⟩
    · have xm := mem_erase.mp (show x ∈ (G.neighborFinset w).erase u by simpa [B,wh] using wx)
      exact mem_erase.mpr ⟨xm.1,(high x).mpr ((saturated h (low_of_not wh)).1 x
        ((G.mem_neighborFinset ..).mp xm.2))⟩
  have cb (w : Fin 13) (hw : w ∈ N) : (B w).card = 1 + (if w ∈ L then 1 else 0) := by
    by_cases wh : w ∈ H
    · have hd := (high w).mp wh
      have wl : w ∉ L := fun a => by have := (low w).mp a; omega
      simp [B,wh,wl]
    · have hd := low_of_not wh
      have wl := (low w).mpr hd
      have uw := (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset ..).mp hw).symm
      simp [B,wh,wl,card_erase_of_mem uw,hd]
  have cnt := card_le_card contained
  rw [card_biUnion dis,sum_congr rfl cb,sum_add_distrib,← card_filter,card_erase_of_mem hu] at cnt
  have hn : N.card = 4 := (high u).mp hu
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,hn,filter_mem_eq_inter] using cnt

theorem thirteen_edges {G : SimpleGraph (Fin 13)} (h : qualifies 4 G) : 24 ≤ G.edgeSet.ncard := by
  classical
  let L := univ.filter (fun v => G.degree v = 3)
  let H := univ.filter (fun v => G.degree v = 4)
  have high (v : Fin 13) : v ∈ H ↔ G.degree v = 4 := by simp [H]
  have low (v : Fin 13) : v ∈ L ↔ G.degree v = 3 := by simp [L]
  have types (v : Fin 13) : G.degree v = 3 ∨ G.degree v = 4 := by
    have b := local_lower h v
    have d := h.1 v
    rw [degree_ncard] at d
    omega
  have population (v : Fin 13) :
      (if G.degree v = 3 then 1 else 0) + (if G.degree v = 4 then 1 else 0) = 1 := by
    rcases types v with hv|hv <;> simp [hv]
  have degree (v : Fin 13) : G.degree v = 3 + (if G.degree v = 4 then 1 else 0) := by
    rcases types v with hv|hv <;> simp [hv]
  have pop := sum_congr (s₁ := (univ : Finset (Fin 13))) rfl (fun v _ => population v)
  have deg := sum_congr (s₁ := (univ : Finset (Fin 13))) rfl (fun v _ => degree v)
  simp only [sum_add_distrib,← card_filter,edge_double,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at pop deg
  change L.card + H.card = 13 at pop
  change 2*G.edgeSet.ncard = 13*3 + H.card at deg
  by_contra few
  have hsmall : H.card ≤ 7 := by omega
  have noLL (v : Fin 13) (hv : v ∈ L) : ((G.neighborFinset v) ∩ H).card = 3 := by
    have sub : G.neighborFinset v ⊆ H := fun w hw => (high _).mpr
      ((saturated h ((low v).mp hv)).1 w ((G.mem_neighborFinset ..).mp hw))
    rw [inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree]
    exact (low v).mp hv
  have inc := incidence G L H
  rw [sum_const_nat noLL] at inc
  have cap := sum_le_sum (s := H) (f := fun u => ((G.neighborFinset u) ∩ L).card) (g := fun _ => 2) (fun u hu => by
    have := neighbor_budget h H L high low u hu
    omega)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  omega


end DiameterTwoMinimum

theorem OMA.solution : OMA.R_mo_66384_R1.H3 :=
  fun _ h => DiameterTwoMinimum.thirteen_edges h
