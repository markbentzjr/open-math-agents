import OMAStatements.S_oeis_a371761

open OMA.S_oeis_a371761

private lemma azero (n : ℕ) : A (n+1) 0 = 0 := by
  simp [A]

private lemma logpred (n : ℕ) : Nat.log2 (2^(n+1)-1) = n := by
  have hp : 0 < 2^n := pow_pos (by decide) _
  have he : 2^(n+1) = 2 * 2^n := by rw [pow_succ]; omega
  apply (Nat.log2_eq_iff (by omega)).2
  constructor <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a371761.main := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [A, B]
    | succ k => simp [A, B]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp only [azero]
      rw [B]
      have hp : 1 < 2 ^ (n+1) := by have := pow_pos (show 0 < 2 by decide) n; rw [pow_succ]; omega
      simp [logpred]
    | succ k =>
      have hp : 1 < 2 ^ (n+1) := by have := pow_pos (show 0 < 2 by decide) n; rw [pow_succ]; omega
      have hsub : 2^(n+1)-2^n=2^n := by rw [pow_succ]; omega
      rw [B]
      simp only [if_neg (by omega : ¬ 2^(n+1) ≤ 1), logpred, if_neg (by omega : ¬ n+1+(k+1) ≤ n+1)]
      simp only [hsub, show n + 1 + (k + 1) - n - 1 = k + 1 by omega]
      rw [A]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j]