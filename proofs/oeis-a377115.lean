import OMAStatements.S_oeis_a377115

open OMA.S_oeis_a377115 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377115.main) := fun h => by
  obtain ⟨w, p⟩ := ((h 7 (by norm_num)).2 [14, 4, 4, 2, 12, 1, 11, 5, 1, 18] (by simp [displayed])).1
  have b : Nat.nth (fun n => 7 ∣ a n) 1 = 8 := (by decide +kernel : Nat.count (fun n => 7 ∣ a n) 8 = 1) ▸ Nat.nth_count (by decide +kernel : 7 ∣ a 8)
  have := p 0
  rw [gap, zero_add, Nat.nth_zero_of_zero (by decide), b] at this
  exact (by decide : ∀ r < 10, [14, 4, 4, 2, 12, 1, 11, 5, 1, 18].getD r 0 ≠ 8 - 0) _ (Nat.mod_lt _ (by decide)) this.symm
