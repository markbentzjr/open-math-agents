import OMAStatements.S_oeis_a063116

/-!
# A063116: A(B(n-1)+1) - A(B(n-2)+1) = 2*(8n-7)

With n = m + 2: B(m+1)+1 = 4m+6 and B(m)+1 = 4m+2, so the two triangular numbers are
(2m+3)(4m+7) and (2m+1)(4m+3), whose difference is 16m+18 = 2*(8n-7) = a(n).
-/

open OMA.S_oeis_a063116 in
theorem OMA.solution : type_of% @OMA.S_oeis_a063116.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : A (B (m + 2 - 1) + 1) = (2 * m + 3) * (4 * m + 7) := by
    rw [show B (m + 2 - 1) + 1 = 4 * m + 6 by simp only [B]; omega, A,
      show (4 * m + 6) * (4 * m + 6 + 1) = 2 * ((2 * m + 3) * (4 * m + 7)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have h2 : A (B (m + 2 - 2) + 1) = (2 * m + 1) * (4 * m + 3) := by
    rw [show B (m + 2 - 2) + 1 = 4 * m + 2 by simp only [B]; omega, A,
      show (4 * m + 2) * (4 * m + 2 + 1) = 2 * ((2 * m + 1) * (4 * m + 3)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [h1, h2, a, if_neg (by omega), if_neg (by omega)]
  push_cast
  ring
