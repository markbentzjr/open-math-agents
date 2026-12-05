import OMAStatements.S_oeis_a377117

open OMA.S_oeis_a377117 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377117.main) := fun h => by
  have := h.2 3 [1, 2, 8, 9, 4] (by simp [reportedPeriods]) 1
  have b : Nat.nth (fun n => 3 ∣ a n) 1 = 4 := (by decide : Nat.count (fun n => 3 ∣ a n) 4 = 1) ▸ Nat.nth_count (by decide : 3 ∣ a 4)
  have c : Nat.nth (fun n => 3 ∣ a n) 2 = 5 := (by decide : Nat.count (fun n => 3 ∣ a n) 5 = 2) ▸ Nat.nth_count (by decide : 3 ∣ a 5)
  simp [gap, b, c] at this
