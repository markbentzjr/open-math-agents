import FormalConjectures.Wikipedia.SnakeInTheBox

/-! The first nine-dimensional 191-edge witness of Orland, Fagan et al.,
“A census of new snake-in-the-box records”, arXiv:2607.15270, from
Math-AI-Caltech/Snake-in-the-Box, record_snakes.csv.zip. Credit: @Deldor14. -/
open SimpleGraph SnakeInBox symmDiff

namespace OMA.Snake
private def check {V : Type*} [DecidableEq V] (adj : V → V → Bool) : List V → Bool
  | u::v::xs => adj u v && xs.all (fun z => z != u && !(adj u z)) && check adj (v::xs)
  | _ => true

private lemma realize {V : Type*} [DecidableEq V] (G : SimpleGraph V) (adj : V → V → Bool)
    (ha : ∀ u v, adj u v = true ↔ G.Adj u v) (xs : List V) (u : V)
    (hc : check adj (u::xs) = true) :
    ∃ v, ∃ p : G.Walk u v, p.support = u::xs ∧ p.IsPath ∧ p.toSubgraph.IsInduced := by
  induction xs generalizing u with
  | nil =>
    refine ⟨u,.nil,rfl,Walk.IsPath.nil,?_⟩
    intro x hx y hy hxy
    simp only [Walk.mem_verts_toSubgraph,Walk.support_nil,List.mem_singleton] at hx hy
    exact (hxy.ne (hx.trans hy.symm)).elim
  | cons v xs ih =>
    simp only [check,Bool.and_eq_true] at hc
    obtain ⟨w,p,hs,hp,hi⟩ := ih v hc.2
    have huv := (ha u v).mp hc.1.1
    have none (z : V) (hz : z ∈ xs) : z ≠ u ∧ ¬G.Adj u z := by
      have H := List.all_eq_true.mp hc.1.2 z hz
      have H' : z ≠ u ∧ adj u z = false := by simpa using H
      exact ⟨H'.1,fun hadj => Bool.noConfusion (H'.2.symm.trans ((ha u z).mpr hadj))⟩
    refine ⟨w,.cons huv p,by simp [hs],hp.cons ?_,?_⟩
    · rw [hs,List.mem_cons]
      rintro (h|h)
      · exact huv.ne h
      · exact (none _ h).1 rfl
    · intro x hx y hy hxy
      rw [Walk.mem_verts_toSubgraph] at hx hy
      simp only [Walk.support_cons,List.mem_cons] at hx hy
      change (G.subgraphOfAdj huv ⊔ p.toSubgraph).Adj x y
      have unique (z : V) (hz : z ∈ p.support) (hadj : G.Adj u z) : z = v := by
        rw [hs,List.mem_cons] at hz
        exact hz.elim id fun h => ((none _ h).2 hadj).elim
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy.ne rfl).elim
      · rw [unique _ hy hxy]
        exact Or.inl (subgraphOfAdj_adj_self huv)
      · rw [unique _ hx hxy.symm]
        exact Or.inl (subgraphOfAdj_adj_self huv).symm
      · exact Or.inr (hi (p.mem_verts_toSubgraph.mpr hx) (p.mem_verts_toSubgraph.mpr hy) hxy)

private def adj (a b : Finset (Fin 9)) := decide ((a ∆ b).card = 1)
private theorem adj_iff (a b : Finset (Fin 9)) : adj a b = true ↔ (Hypercube 9).Adj a b := by
  simp only [adj,decide_eq_true_eq,Hypercube,fromRel_adj]
  rw [symmDiff_comm b a]
  constructor
  · intro h
    refine ⟨?_,Or.inl h⟩
    rintro rfl
    simp at h
  · exact fun h => h.2.elim id id

private def tail : List (Finset (Fin 9)) := [1,17,19,18,26,30,28,29,13,15,7,6,70,78,76,72,200,192,193,209,211,210,214,222,220,221,205,207,199,455,471,469,468,452,460,462,458,474,475,473,457,393,397,413,412,414,406,402,400,144,152,153,155,159,151,149,133,132,140,142,138,130,131,387,259,258,266,270,268,260,276,277,279,287,283,281,280,344,348,350,342,338,339,337,321,325,333,335,331,75,91,95,87,85,84,80,112,114,118,126,124,125,109,105,361,377,379,378,362,366,364,356,372,373,375,359,295,303,301,317,316,318,310,306,307,305,289,288,296,424,168,160,161,177,179,178,186,190,188,189,173,175,167,166,422,420,436,437,439,447,443,427,491,495,493,485,481,497,499,498,502,510,508,504,248,249,251,255,247,245,244,228,236,238,234,226,227,99,35,34,42,46,44,36,37,53,55,63,59,57,56].map fun n => Finset.univ.filter fun i : Fin 9 => n.testBit i
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certificate : check adj (∅::tail) = true := by decide +kernel

end OMA.Snake
open OMA.Snake in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @SnakeInBox.snake_dim_nine_lower_bound := by
  obtain ⟨v,p,hs,hp,hi⟩ := realize (Hypercube 9) adj adj_iff tail ∅ certificate
  have hlen := congrArg List.length hs
  rw [Walk.length_support, List.length_cons] at hlen
  have hl : p.length = 191 := by simpa only [show tail.length = 191 from rfl] using Nat.succ.inj hlen
  apply Nat.le_trans (show 190 ≤ 191 by decide)
  apply le_csSup (s := {k | ∃ S, IsSnakeInGraphOfLength (Hypercube 9) S k})
  · refine ⟨Fintype.card (Finset (Fin 9)),?_⟩
    rintro k ⟨S,_,a,b,q,hq,_,rfl⟩
    exact hq.length_lt.le
  · exact ⟨p.toSubgraph,hi,∅,v,p,hp,rfl,hl⟩
