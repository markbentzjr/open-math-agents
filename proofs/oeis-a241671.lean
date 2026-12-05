import OMAStatements.S_oeis_a241671

open OMA.S_oeis_a241671

private theorem board_bounds (i : ℕ) :
    (∀ x : ℤ, (i : ℤ) < x → board i x = x) ∧
    (∀ x : ℤ, -1 ≤ x → x ≤ i → -1 ≤ board i x ∧ board i x ≤ i) ∧
    (i : ℤ) - 1 ≤ board i i := by
  induction i with
  | zero =>
    simp [board]
    exact fun _ lo hi => ⟨lo, hi⟩
  | succ i ih =>
    obtain ⟨hfixed, hrange, hfront⟩ := ih
    have hi := hrange i (by omega) (by omega)
    have hp := hrange ((i : ℤ) - 1) (by omega) (by omega)
    let j := jump (board i) i
    have hj : j = board i i - board i ((i : ℤ) - 1) := rfl
    have hnext := hfixed ((i : ℤ) + 1) (by omega)
    have hbj : -1 ≤ board i j ∧ board i j ≤ (i : ℤ) + 1 := by
      by_cases h : j ≤ (i : ℤ)
      · have h' := hrange j (by omega) h
        omega
      · rw [hfixed j (by omega)]
        omega
    simp only [Nat.cast_succ]
    change (∀ x : ℤ, (i : ℤ) + 1 < x →
      (if x = i then board i j else if x = j then board i i else board i x) = x) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp [show x ≠ (i : ℤ) by omega, show x ≠ j by omega, hfixed x (by omega)]
    · intro x hx hx'
      change -1 ≤ (if x = i then board i j else if x = j then board i i else board i x) ∧
        (if x = i then board i j else if x = j then board i i else board i x) ≤ (i : ℤ) + 1
      by_cases he : x = (i : ℤ)
      · simpa only [if_pos he] using hbj
      · by_cases he' : x = j
        · simp only [if_neg he, if_pos he']
          omega
        · simp only [if_neg he, if_neg he']
          by_cases h : x ≤ (i : ℤ)
          · have := hrange x hx h
            omega
          · rw [hfixed x (by omega)]
            omega
    · change (i : ℤ) + 1 - 1 ≤
        (if (i : ℤ) + 1 = i then board i j else
         if (i : ℤ) + 1 = j then board i i else board i ((i : ℤ) + 1))
      simp only [if_neg (show (i : ℤ) + 1 ≠ i by omega)]
      split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a241671.main := by
  intro k hk hz
  obtain _ | k := k
  · omega
  obtain _ | i := k
  · exact False.elim ((by decide : a065806 1 ≠ 0) hz)
  change jump (board (i + 1)) ((i : ℤ) + 1) + 1 = 0 at hz
  change jump (board i) (i : ℤ) + 1 = (↑(i + 2) : ℤ)
  obtain ⟨hfixed, hrange, _⟩ := board_bounds i
  have hi := hrange i (by omega) (by omega)
  let j := jump (board i) i
  change j + 1 = (↑(i + 2) : ℤ)
  push_cast
  by_contra h
  have hne : (i : ℤ) + 1 ≠ j := by omega
  have htop := hfixed ((i : ℤ) + 1) (by omega)
  have hbound := (board_bounds (i+1)).2.1 i (by omega) (by omega)
  unfold jump at hz
  rw [show (i : ℤ) + 1 - 1 = i by omega] at hz
  have hv : board (i+1) ((i : ℤ) + 1) = (i : ℤ) + 1 := by
    change (if (i : ℤ) + 1 = i then board i j else
      if (i : ℤ) + 1 = j then board i i else board i ((i : ℤ) + 1)) = _
    rw [if_neg (by omega), if_neg hne, htop]
  rw [hv] at hz
  omega
