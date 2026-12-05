import OMAStatements.S_oeis_a308355

open OMA.S_oeis_a308355 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308355.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 1 (by decide)
  have e : common [1] (row M) = 2 := hM M (Nat.le_refl M)
  generalize row M = r at e
  cases r with
  | nil => cases e
  | cons a r =>
    by_cases ha : 1 = a <;> simp [common, ha] at e <;> omega
