import OMAStatements.S_oeis_a316232

open OMA.S_oeis_a316232

/-- Test the endpoints of all move lists of exactly the given length. -/
private def someEndpoint (accept : ℕ × ℕ → Bool) : ℕ → (ℕ × ℕ) → Bool
  | 0, p => accept p
  | d + 1, p => someEndpoint accept d (move p false) || someEndpoint accept d (move p true)

/-- Any accepted endpoint makes the test at its move count return true. -/
private theorem someEndpoint_of_follow (accept : ℕ × ℕ → Bool) (p : ℕ × ℕ)
    (moves : List Bool) (h : accept (follow p moves) = true) :
    someEndpoint accept moves.length p = true := by
  induction moves generalizing p with
  | nil => exact h
  | cons first rest ih =>
    change someEndpoint accept (rest.length + 1) p = true
    rw [someEndpoint, Bool.or_eq_true]
    cases first
    · exact Or.inl (ih (move p false) h)
    · exact Or.inr (ih (move p true) h)

private def diagonal (p : ℕ × ℕ) : Bool := p.1 == p.2

private def diagonalBelow100 (p : ℕ × ℕ) : Bool :=
  diagonal p && decide (p.1 < 100)

private theorem reaches100 : reaches 8 0 12 100 := by
  exact ⟨[false, false, false, true, false, true, false, false, false, true, false, false],
    rfl, rfl⟩

private theorem reaches64 : reaches 8 0 28 64 := by
  exact ⟨List.replicate 21 false ++ (true :: List.replicate 6 false), rfl, rfl⟩

set_option maxHeartbeats 2000000 in
private theorem noEarlierDiagonal :
    (List.range 12).all (fun d => !(someEndpoint diagonal d (8, 0))) = true := by
  decide

set_option maxHeartbeats 2000000 in
private theorem noSmallerAtTwelve : someEndpoint diagonalBelow100 12 (8, 0) = false := by
  decide

private theorem minimumSteps : a304027 8 0 = 12 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨100, reaches100⟩, ?_⟩
  intro d hd
  by_contra! h
  rcases hd with ⟨m, moves, hlen, hend⟩
  have hFound := someEndpoint_of_follow diagonal (8, 0) moves (by simp [diagonal, hend])
  rw [hlen] at hFound
  have hNone := List.all_eq_true.mp noEarlierDiagonal d (List.mem_range.mpr h)
  simp [hFound] at hNone

private theorem tableEntry : T 8 0 = 100 := by
  unfold T
  rw [minimumSteps]
  apply IsLeast.csInf_eq
  refine ⟨reaches100, ?_⟩
  intro m hm
  by_contra! h
  rcases hm with ⟨moves, hlen, hend⟩
  have hFound := someEndpoint_of_follow diagonalBelow100 (8, 0) moves
    (by simp [diagonalBelow100, diagonal, hend, h])
  simp [hlen, noSmallerAtTwelve] at hFound

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316232.main) := by
  intro h
  have hLeast := h 8 0 (by decide)
  have hBound : T 8 0 ≤ 64 := hLeast.2 (show ∃ d, reaches 8 0 d 64 from ⟨28, reaches64⟩)
  rw [tableEntry] at hBound
  exact (by decide : ¬ (100 : ℕ) ≤ 64) hBound
