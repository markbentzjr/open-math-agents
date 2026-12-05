import OMAStatements.S_oeis_a316678

open OMA.S_oeis_a316678 (orbit step)

private def cyclePoints : Finset ℕ := {1376, 8016, 5346, 2970, 1650}

private theorem cycleEdges :
    step 1376 = 8016 ∧ step 8016 = 5346 ∧ step 5346 = 2970 ∧
      step 2970 = 1650 ∧ step 1650 = 1376 := by
  decide

private theorem cycleFacts {x : ℕ} (hx : x ∈ cyclePoints) :
    step x ∈ cyclePoints ∧ step x ≠ x ∧ x ≤ 8016 := by
  rcases cycleEdges with ⟨h1376, h8016, h5346, h2970, h1650⟩
  simp only [cyclePoints, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp only [h1376, h8016, h5346, h2970, h1650] <;> decide

private theorem orbitInCycle (k : ℕ) : orbit 1376 k ∈ cyclePoints := by
  induction k with
  | zero => decide
  | succ k ih => exact (cycleFacts ih).1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316678.main) := by
  intro h
  rcases h 1376 (by decide) with ⟨k, hk⟩ | hgrow
  · exact (cycleFacts (orbitInCycle k)).2.1 hk
  · obtain ⟨N, hN⟩ := hgrow 8016
    exact (not_lt_of_ge (cycleFacts (orbitInCycle N)).2.2) (hN N le_rfl)
