import OMAStatements.S_oeis_a248573

open OMA.S_oeis_a248573

/-- The Collatz-Terras shortcut map whose inverse steps form the rows. -/
private def terrasStep (x : ℕ) : ℕ :=
  if Even x then x / 2 else (3 * x + 1) / 2

private theorem mem_children_iff {x y : ℕ} :
    x ∈ children y ↔ terrasStep x = y := by
  by_cases hy : y % 3 = 2 <;>
    simp only [children, hy, if_true, if_false, List.mem_cons, List.not_mem_nil,
      or_false, terrasStep, Nat.even_iff] <;>
    split <;> omega

-- From row 2 onward, the rows enumerate successive preimages of 4.
private theorem mem_row_add_two_iff (k x : ℕ) :
    x ∈ row (k + 2) ↔ terrasStep^[k] x = 4 := by
  induction k generalizing x with
  | zero => simp [row]
  | succ k ih =>
    rw [show row (k + 1 + 2) = (row (k + 2)).flatMap children from rfl,
      List.mem_flatMap, Function.iterate_succ_apply]
    constructor
    · rintro ⟨parent, hp, hx⟩
      rw [mem_children_iff.mp hx]
      exact (ih parent).mp hp
    · intro hx
      exact ⟨terrasStep x, (ih _).mpr hx, mem_children_iff.mpr rfl⟩

private theorem terras_hits_of_mem_row {x l : ℕ} (hx : x ∈ row l) :
    ∃ k : ℕ, terrasStep^[k] x = 1 := by
  match l with
  | 0 =>
    exact ⟨0, by simpa [row] using hx⟩
  | 1 =>
    have h2 : x = 2 := by simpa [row] using hx
    subst x
    exact ⟨1, by decide⟩
  | k + 2 =>
    have h4 := (mem_row_add_two_iff k x).mp hx
    have h1 : terrasStep^[2] 4 = 1 := by decide
    exact ⟨2 + k, by simpa only [Function.iterate_add_apply, h4] using h1⟩

-- On a path that first hits 1 after at least two steps, the final two
-- edges must be 4 to 2 and 2 to 1. The other predecessor of 2 is 1 itself.
private theorem mem_row_of_terras_hits {x : ℕ} (h : ∃ k : ℕ, terrasStep^[k] x = 1) :
    ∃ l : ℕ, x ∈ row l := by
  have hit := Nat.find_spec h
  match hm : Nat.find h with
  | 0 =>
    rw [hm] at hit
    exact ⟨0, by simpa [row] using hit⟩
  | 1 =>
    rw [hm, Function.iterate_one] at hit
    have hx := mem_children_iff.mpr hit
    exact ⟨1, by simpa [row, children] using hx⟩
  | k + 2 =>
    rw [hm, Function.iterate_succ_apply', Function.iterate_succ_apply'] at hit
    have h2 : terrasStep (terrasStep^[k] x) = 2 := by
      simpa [children] using mem_children_iff.mpr hit
    have h14 : terrasStep^[k] x = 1 ∨ terrasStep^[k] x = 4 := by
      simpa [children] using mem_children_iff.mpr h2
    have hne : terrasStep^[k] x ≠ 1 := by
      intro h1
      have hmin := Nat.find_min' h h1
      omega
    exact ⟨k + 2, (mem_row_add_two_iff k x).mpr (h14.resolve_left hne)⟩

private theorem collatz_two_steps_of_not_even {x : ℕ} (hx : ¬ Even x) :
    collatzStep (collatzStep x) = terrasStep x := by
  have he : Even (3 * x + 1) := by
    rw [Nat.even_iff] at hx ⊢
    omega
  simp [collatzStep, terrasStep, hx, he]

-- In the ordinary orbit an odd step is immediately followed by a halving.
private theorem terras_hits_of_collatz_hits {k x : ℕ} (h : collatzStep^[k] x = 1) :
    ∃ j : ℕ, terrasStep^[j] x = 1 := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    cases k with
    | zero => exact ⟨0, h⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at h
      by_cases he : Even x
      · obtain ⟨j, hj⟩ := ih k (Nat.lt_succ_self k) h
        exact ⟨j + 1, by
          simpa only [Function.iterate_succ_apply, collatzStep, terrasStep, if_pos he] using hj⟩
      · cases k with
        | zero =>
          have h1 : collatzStep x = 1 := h
          rw [collatzStep, if_neg he] at h1
          rw [Nat.even_iff] at he
          omega
        | succ k =>
          rw [Function.iterate_succ_apply] at h
          obtain ⟨j, hj⟩ := ih k (by omega) h
          exact ⟨j + 1, by
            simpa only [Function.iterate_succ_apply, collatz_two_steps_of_not_even he] using hj⟩

private theorem collatz_hits_of_terras_hits {k x : ℕ} (h : terrasStep^[k] x = 1) :
    ∃ j : ℕ, collatzStep^[j] x = 1 := by
  induction k generalizing x with
  | zero => exact ⟨0, h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨j, hj⟩ := ih h
    by_cases he : Even x
    · exact ⟨j + 1, by
        simpa only [Function.iterate_succ_apply, collatzStep, terrasStep, if_pos he] using hj⟩
    · exact ⟨j + 2, by
        simpa only [Function.iterate_succ_apply, collatz_two_steps_of_not_even he] using hj⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a248573.main := by
  constructor
  · intro h x hx
    obtain ⟨k, hk⟩ := h x (by
      rw [Nat.odd_iff] at hx
      omega)
    exact mem_row_of_terras_hits (terras_hits_of_collatz_hits hk)
  · intro h x hx
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases he : Even x
      · have hp : 0 < x / 2 := by
          rw [Nat.even_iff] at he
          omega
        obtain ⟨j, hj⟩ := ih (x / 2) (by omega) hp
        exact ⟨j + 1, by
          simpa only [Function.iterate_succ_apply, collatzStep, if_pos he] using hj⟩
      · obtain ⟨l, hl⟩ := h x (Nat.not_even_iff_odd.mp he)
        obtain ⟨k, hk⟩ := terras_hits_of_mem_row hl
        exact collatz_hits_of_terras_hits hk
