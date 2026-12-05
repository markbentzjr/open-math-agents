import OMAStatements.S_arxiv_2504_00169

namespace OMA.P_arxiv_2504_00169

open OMA.S_arxiv_2504_00169

def gemFirst (v : Fin 5) : Fin 2 := if v = 0 ∨ v = 4 then 1 else 0
def gemSecond (v : Fin 5) : Fin 2 := if v = 1 ∨ v = 2 then 1 else 0

def pathFirst (v : Fin 4) : Fin 2 := if v.val < 2 then 0 else 1
def pathSecond (v : Fin 4) : Fin 2 := if v.val % 2 = 0 then 0 else 1

lemma sets_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (h : n < t) : connectedSets G t = ∅ := by
  unfold connectedSets
  apply Finset.filter_eq_empty_iff.mpr
  intro s _ hs
  have hcard : s.card ≤ n := by simpa using s.card_le_univ
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma gemFinite (t : Fin 6) :
    multisetComposition gem gemFirst t = multisetComposition gem gemSecond t := by
  fin_cases t <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma pathFinite (t : Fin 5) (a : Fin 2) :
    sumComposition (SimpleGraph.pathGraph 4) pathFirst t a =
      sumComposition (SimpleGraph.pathGraph 4) pathSecond t a := by
  fin_cases t <;> fin_cases a <;> decide

lemma gem_not_iso : ¬ LabelIsomorphic gem gemFirst gemSecond := by
  rintro ⟨e, he⟩
  have hu (u : Fin 5) : (∀ v, v ≠ u → gem.Adj u v) → u = 4 := by
    revert u
    decide
  have he4 : e 4 = 4 := by
    apply hu
    intro v hv
    let w := e.symm v
    have hw : e w = v := e.apply_symm_apply v
    have h4 : w ≠ 4 := by
      intro h
      apply hv
      rw [← hw, h]
    rw [← hw]
    exact e.map_rel_iff.mpr ⟨Ne.symm h4, Or.inl rfl⟩
  have h := he 4
  rw [he4] at h
  revert h
  decide

lemma path_not_iso : ¬ LabelIsomorphic (SimpleGraph.pathGraph 4) pathFirst pathSecond := by
  rintro ⟨e, he⟩
  have hproper : ∀ u v : Fin 4, (SimpleGraph.pathGraph 4).Adj u v →
      pathSecond u ≠ pathSecond v := by decide
  have hedge : (SimpleGraph.pathGraph 4).Adj (0 : Fin 4) 1 := by decide
  apply hproper (e 0) (e 1) (e.map_rel_iff.mpr hedge)
  rw [← he 0, ← he 1]
  decide

end OMA.P_arxiv_2504_00169

open OMA.S_arxiv_2504_00169 OMA.P_arxiv_2504_00169 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00169.main := by
  constructor
  · refine ⟨gemFirst, gemSecond, ?_, gem_not_iso⟩
    intro t
    by_cases ht : t < 6
    · exact gemFinite ⟨t, ht⟩
    · simp [multisetComposition, sets_empty gem (show 5 < t by omega)]
  · refine ⟨pathFirst, pathSecond, ?_, path_not_iso⟩
    intro t a
    by_cases ht : t < 5
    · exact pathFinite ⟨t, ht⟩ a
    · simp [sumComposition, sets_empty (SimpleGraph.pathGraph 4) (show 4 < t by omega)]
