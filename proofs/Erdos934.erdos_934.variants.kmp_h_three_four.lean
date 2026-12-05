import FormalConjectures.ErdosProblems.«934»

-- Problem: Erdős Problem 934 — kmp h three four
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/934.lean:150 (declaration Erdos934.erdos_934.variants.kmp_h_three_four)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open SimpleGraph Finset

namespace OMA934

lemma t3 {V : Type*} (G : SimpleGraph V) (a b : V) :
    ((3 : ℕ) : ℕ∞) ≤ G.edist a b ↔ a ≠ b ∧ ¬ G.Adj a b ∧ G.commonNeighbors a b = ∅ := by
  rw [← two_lt_edist_iff]
  exact ⟨lt_of_lt_of_le (by norm_num), fun h => by
    rw [show ((3 : ℕ) : ℕ∞) = 2 + 1 by norm_num]; exact Order.add_one_le_of_lt h⟩

theorem mem_big (n : ℕ) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 4) (hE : 1000 ≤ G.edgeSet.ncard) :
    Erdos934.HasFarEdges G 3 := by
  classical
  have hd : ∀ v, (G.neighborFinset v).card ≤ 4 := fun v => by
    rw [← Set.ncard_coe_finset, coe_neighborFinset]; exact hdeg v
  have hEc : 1000 ≤ G.edgeFinset.card := by rwa [← Set.ncard_coe_finset, coe_edgeFinset]
  obtain ⟨e, he⟩ : G.edgeFinset.Nonempty := by rw [← card_pos]; omega
  induction e using Sym2.ind with | _ u v =>
  have hb : ∀ {α : Type} [DecidableEq α] (s : Finset (Fin n)) (t : Fin n → Finset α),
      (∀ a, (t a).card ≤ 4) → (s.biUnion t).card ≤ 4 * s.card := fun s t ht =>
    card_biUnion_le.trans (by simpa [mul_comm] using sum_le_card_nsmul s _ 4 fun a _ => ht a)
  let N (s : Finset (Fin n)) := s ∪ s.biUnion (G.neighborFinset ·)
  have hN : ∀ s, (N s).card ≤ 5 * s.card := fun s =>
    (card_union_le _ _).trans (by have := hb s (G.neighborFinset ·) hd; omega)
  have hm : ∀ s y, y ∈ N s ↔ y ∈ s ∨ ∃ a ∈ s, G.Adj a y := by simp [N]
  have := hN {u, v}
  have := hN (N {u, v})
  have := card_le_two (a := u) (b := v)
  have := hb (N (N {u, v})) (G.incidenceFinset ·) fun a => by
    rw [card_incidenceFinset_eq_degree, ← card_neighborFinset_eq_degree]; exact hd a
  obtain ⟨f, hf⟩ : (G.edgeFinset \ (N (N {u, v})).biUnion (G.incidenceFinset ·)).Nonempty := by
    rw [← card_pos]; have := le_card_sdiff ((N (N {u, v})).biUnion (G.incidenceFinset ·)) G.edgeFinset; omega
  rw [mem_sdiff] at hf
  induction f using Sym2.ind with | _ w x =>
  have hnB : ∀ y, y ∈ s(w, x) → y ∉ N (N {u, v}) := fun y hy hyB =>
    hf.2 (mem_biUnion.2 ⟨y, hyB, (mem_incidenceFinset _ _ _).2 ⟨mem_edgeFinset.1 hf.1, hy⟩⟩)
  refine ⟨u, v, w, x, by simpa using he, by simpa using hf.1, fun a ha b hb => ?_⟩
  have haS : a ∈ ({u, v} : Finset (Fin n)) := by aesop
  have hbB := hnB b (by aesop)
  rw [t3]
  simp only [hm] at hbB
  exact ⟨by rintro rfl; exact hbB (.inl (.inl haS)), fun h => hbB (.inl (.inr ⟨a, haS, h⟩)),
    Set.eq_empty_iff_forall_notMem.2 fun c hc => hbB (.inr ⟨c, .inr ⟨a, haS, hc.1⟩, hc.2.symm⟩)⟩

def M (i : Fin 35) : ℕ := [7, 11, 19, 35, 67, 13, 21, 37, 69, 25, 41, 73, 49, 81, 97, 14, 22, 38, 70, 26, 42, 74, 50,
    82, 98, 28, 44, 76, 52, 84, 100, 56, 88, 104, 112].getD i 0

def KG : SimpleGraph (Fin 35) := .fromRel fun i j => M i &&& M j = 0

instance : DecidableRel KG.Adj := fun i j => by unfold KG; infer_instance

lemma KGd (v : Fin 35) : KG.degree v = 4 := by
  revert v; decide +kernel

lemma KG_deg (v : Fin 35) : (KG.neighborSet v).ncard ≤ 4 := by
  rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree, KGd]

lemma KG_edges : 70 ≤ KG.edgeSet.ncard := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have := KG.sum_degrees_eq_twice_card_edges
  simp only [KGd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

def close (a b : Fin 35) : Bool :=
  let x := M a &&& M b
  x == 0 || (x &&& (x - 1)) != 0

lemma close_spec : ∀ a b : Fin 35, close a b = true →
    a = b ∨ KG.Adj a b ∨ ∃ c, KG.Adj a c ∧ KG.Adj c b := by
  decide +kernel

def keyB : Bool :=
  (List.finRange 35).all fun u => ((List.finRange 35).filter (KG.Adj u)).all fun v => (List.finRange 35).all fun w =>
    ((List.finRange 35).filter (KG.Adj w)).all fun x => close u w || close u x || close v w || close v x

lemma keyB_true : keyB = true := by decide +kernel

lemma KG_not_far : ¬ Erdos934.HasFarEdges KG 3 := by
  rintro ⟨u, v, w, x, huv, hwx, h⟩
  have hk := keyB_true
  simp only [keyB, List.all_eq_true, List.mem_finRange, true_implies, List.mem_filter,
    decide_eq_true_eq, and_imp] at hk
  have := hk u v huv w x hwx
  simp only [Bool.or_eq_true] at this
  have n {a b : Fin 35} (hc : close a b = true) : ¬ ((3 : ℕ) : ℕ∞) ≤ KG.edist a b := by
    rw [t3]
    rintro ⟨h1, h2, h3⟩
    rcases close_spec a b hc with h | h | ⟨c, hc1, hc2⟩
    · exact h1 h
    · exact h2 h
    · exact h3.subset ⟨hc1, hc2.symm⟩
  rcases this with ((hk | hk) | hk) | hk
  · exact n hk (h u (by simp) w (by simp))
  · exact n hk (h u (by simp) x (by simp))
  · exact n hk (h v (by simp) w (by simp))
  · exact n hk (h v (by simp) x (by simp))

end OMA934

theorem OMA.solution : type_of% @Erdos934.erdos_934.variants.kmp_h_three_four := by
  unfold Erdos934.h
  apply le_csInf
  · exact ⟨1000, fun n G hdeg hE => OMA934.mem_big n G hdeg hE⟩
  · intro m hm
    by_contra hlt
    rw [not_le] at hlt
    exact OMA934.KG_not_far (hm 35 OMA934.KG OMA934.KG_deg (by
      have := OMA934.KG_edges
      omega))
