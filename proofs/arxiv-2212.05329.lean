import OMAStatements.S_arxiv_2212_05329

/-!
Counterexample to Deepthi's conjecture: `G(7; 0,0,0,0,0,0,4)` (a 7-cycle with four pendant
vertices at its last vertex, `p = q = 11`) has a super edge-magic total labeling with magic
constant 26, while the conjectured strength is `2 * 11 + (7 + 3) / 2 = 27`.
Vertex labels in cycle order: 3, 2, 4, 5, 8, 6, 1; pendant labels 7, 9, 10, 11; every edge
`uv` gets `26 - f(u) - f(v)`, and these are exactly 12, …, 22.
-/

namespace OMA.X_arxiv_2212_05329

open OMA.S_arxiv_2212_05329

def k : Fin 7 → ℕ := ![0, 0, 0, 0, 0, 0, 4]

abbrev V := Fin 7 ⊕ (Σ i : Fin 7, Fin (k i))

abbrev G : SimpleGraph V := cycleWithPendants 7 k

instance decAdj : DecidableRel G.Adj := fun x y => by
  unfold G cycleWithPendants
  rw [SimpleGraph.fromRel_adj]
  rcases x with i | ⟨i, t⟩ <;> rcases y with j | ⟨j, u⟩ <;> simp only <;> infer_instance

instance finE : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet G

def vLabel : V → ℕ
  | Sum.inl i => ![3, 2, 4, 5, 8, 6, 1] i
  | Sum.inr ⟨_, t⟩ => 7 + (if t.val = 0 then 0 else t.val + 1)

def eSum : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => vLabel u + vLabel v, fun _ _ => Nat.add_comm _ _⟩

def raw : V ⊕ G.edgeSet → ℕ := Sum.elim vLabel (fun e => 26 - eSum e.val)

lemma raw_bounds : ∀ x, 1 ≤ raw x ∧ raw x ≤ 22 := by decide

def lab (x : V ⊕ G.edgeSet) : Fin 22 := ⟨raw x - 1, by have := raw_bounds x; omega⟩

lemma lab_bij : Function.Bijective lab := by decide

lemma card_V : Nat.card V = 11 := by rw [Nat.card_eq_fintype_card]; decide

lemma card_E : Nat.card G.edgeSet = 11 := by rw [Nat.card_eq_fintype_card]; decide

lemma h22 : 22 = Nat.card V + Nat.card G.edgeSet := by rw [card_V, card_E]

noncomputable def f : V ⊕ G.edgeSet ≃ Fin (Nat.card V + Nat.card G.edgeSet) :=
  (Equiv.ofBijective lab lab_bij).trans (finCongr h22)

lemma f_val (x : V ⊕ G.edgeSet) : (f x).val = raw x - 1 := rfl

lemma part1 : ∀ x : V ⊕ G.edgeSet, raw x - 1 < 11 ↔ x.isLeft := by decide

lemma part2 : ∀ u v (h : G.Adj u v),
    (raw (Sum.inl u) - 1 + 1) + (raw (Sum.inl v) - 1 + 1) +
      (raw (Sum.inr ⟨s(u, v), h⟩) - 1 + 1) = 26 := by decide

lemma semt : IsSuperEdgeMagicTotal G f 26 := by
  refine ⟨fun x => ?_, fun u v h => ?_⟩
  · rw [f_val, card_V]; exact part1 x
  · simp only [f_val]; exact part2 u v h

end OMA.X_arxiv_2212_05329

open OMA.S_arxiv_2212_05329 OMA.X_arxiv_2212_05329 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_05329.main) := by
  intro hmain
  have hmem : (26 : ℕ) ∈ magicConstants G := ⟨f, semt⟩
  have h := hmain 7 k (by norm_num) (by decide) ⟨26, hmem⟩
  rw [card_E] at h
  have := h.2 hmem
  norm_num at this
