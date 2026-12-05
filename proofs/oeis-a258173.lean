import OMAStatements.S_oeis_a258173
import Mathlib

namespace OMA.S_oeis_a258173

lemma walk_zero_false (h : ℕ) : walk 0 h false = 1 := by
  induction h with
  | zero => simp [walk]
  | succ h ih => simp [walk, ih]

lemma walk_succ_false (u h : ℕ) :
    walk (u + 1) h false = ∑ j ∈ Finset.range (h + 1), walk u (j + 1) true := by
  induction h with
  | zero => simp [walk]
  | succ h ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [walk]
    try ring

lemma walk_true_eq (u : ℕ) : ∀ h : ℕ, walk u (h + 1) true = table u h := by
  induction u with
  | zero =>
    intro h
    simp [walk, table, walk_zero_false]
    try ring
  | succ u ih =>
    intro h
    rw [table]
    have e : walk (u + 1) (h + 1) true = walk u (h + 2) true + (h + 1) * walk (u + 1) h false := by
      simp [walk]
    rw [e, walk_succ_false, ih (h + 1)]
    simp only [ih]

end OMA.S_oeis_a258173

theorem OMA.solution : type_of% @OMA.S_oeis_a258173.main := by
  refine ⟨by simp [OMA.S_oeis_a258173.a, OMA.S_oeis_a258173.walk], ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [OMA.S_oeis_a258173.a, Nat.add_sub_cancel]
  rw [OMA.S_oeis_a258173.walk]
  exact OMA.S_oeis_a258173.walk_true_eq k 0
