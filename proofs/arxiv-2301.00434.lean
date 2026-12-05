import OMAStatements.S_arxiv_2301_00434

open OMA.S_arxiv_2301_00434

private theorem capturesOfTwoAdjacent {V : Type} [Fintype V]
    (G : SimpleGraph V) (C : V → ℕ) {u r : V} (h : G.Adj u r) (hu : 2 ≤ C u) :
    CapturesWithin G 1 C r := by
  classical
  let moves (x y : V) : ℕ := if x = u ∧ y = r then 1 else 0
  have hOut (x : V) : (∑ v, moves x v) = if x = u then 1 else 0 := by
    by_cases hx : x = u <;> simp [moves, hx]
  have hIn (x : V) : (∑ v, moves v x) = if x = r then 1 else 0 := by
    by_cases hx : x = r <;> simp [moves, hx]
  let D (x : V) := C x - 2 * (∑ v, moves x v) + ∑ v, moves v x
  change 0 < C r ∨ ∃ D', CopTurn G C D' ∧ (0 < D' r ∨ _)
  right
  refine ⟨D, ⟨moves, ⟨u, r, by simp [moves]⟩, ?_, ?_, fun _ => rfl⟩, Or.inl ?_⟩
  · intro x y hm
    by_cases he : x = u ∧ y = r
    · obtain ⟨rfl, rfl⟩ := he
      exact h
    · simp [moves, he] at hm
  · intro x
    by_cases hx : x = u
    · subst x
      simpa [hOut] using hu
    · simp [hOut, hx]
  · simp [D, hOut, hIn]

private theorem dominatingBound {V : Type} [Fintype V] (G : SimpleGraph V)
    (S S' : Finset V) (hSub : S' ⊆ S)
    (hCover : ∀ r, r ∉ S → ∃ u ∈ S', G.Adj u r) :
    CanWinWithAtMost G (S.card + S'.card) := by
  classical
  let C (v : V) := (if v ∈ S then 1 else 0) + (if v ∈ S' then 1 else 0)
  have hCount (T : Finset V) : (∑ v : V, if v ∈ T then 1 else 0) = T.card := by
    simp [← Finset.sum_filter]
  refine ⟨C, ?_, ?_⟩
  · simp [C, Finset.sum_add_distrib, hCount]
  · intro r
    by_cases hr : r ∈ S
    · exact ⟨0, by simp [CapturesWithin, C, hr]⟩
    · obtain ⟨u, hu, hadj⟩ := hCover r hr
      exact ⟨1, capturesOfTwoAdjacent G C hadj (by simp [C, hSub hu, hu])⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00434.main := by
  intro V inst G _ _
  constructor
  · intro S S' _ hSub hCover
    exact dominatingBound G S S' hSub hCover
  · intro S hS
    simpa [two_mul] using dominatingBound G S S (fun _ h => h) hS
