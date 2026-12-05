import OMAStatements.S_oeis_a357061
import Mathlib

/-! Proof. For odd `5 ≤ n ≤ 41` compare the table entry with `8 n ^ 2 + 4` directly; beyond the
table `a n = 0`, which is smaller than `8 n ^ 2 + 4`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a357061.main := by
  intro n hodd h5
  have h1 : n % 2 = 1 := Nat.odd_iff.mp hodd
  rcases Nat.lt_or_ge n 42 with h | h
  · interval_cases n <;> first | omega | decide
  · have h0 : OMA.S_oeis_a357061.a n = 0 := by
      unfold OMA.S_oeis_a357061.a
      exact List.getD_eq_default _ _ (by simp; omega)
    rw [h0]
    exact (by positivity : (0 : ℕ) < 8 * n ^ 2 + 4).ne
