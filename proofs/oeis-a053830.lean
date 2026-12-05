import OMAStatements.S_oeis_a053830

-- Problem: A053830: Sum of digits of (n written in base 9).
-- Upstream: formal-conjectures statements/oeis-a053830.lean:0 (declaration OMA.S_oeis_a053830.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: a(n) = n % 9 + a(n / 9), hence by induction on m: a(9^m + j) = 1 + a(j) for j < 9^m
-- (adding 9^m to a number below 9^m puts one new digit 1 in front). Take K = n.

namespace H07A053830

open OMA.S_oeis_a053830

theorem a_zero : a 0 = 0 := by
  simp [a]

theorem a_step (n : ℕ) : a n = n % 9 + a (n / 9) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · unfold a
    rw [Nat.digits_def' (by norm_num : 1 < 9) h, List.sum_cons]

theorem a_one : a 1 = 1 := by
  simpa [a_zero] using a_step 1

theorem a_shift (m : ℕ) : ∀ j : ℕ, j < 9 ^ m → a (9 ^ m + j) = 1 + a j := by
  induction m with
  | zero =>
    simp only [pow_zero]
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [a_zero, a_one]
  | succ m ih =>
    intro j hj
    rw [pow_succ] at hj ⊢
    have h := a_step (9 ^ m * 9 + j)
    rw [show (9 ^ m * 9 + j) % 9 = j % 9 by omega,
      show (9 ^ m * 9 + j) / 9 = 9 ^ m + j / 9 by omega,
      ih (j / 9) (by omega)] at h
    have := a_step j
    omega

theorem lt_pow9 (n : ℕ) : n < 9 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

end H07A053830

open OMA.S_oeis_a053830 H07A053830 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053830.main := by
  intro n _
  refine ⟨n, fun k hk => ?_⟩
  have hlt : n < 9 ^ k :=
    calc n < 9 ^ n := lt_pow9 n
      _ ≤ 9 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  constructor
  · omega
  · unfold rowEntry A173529
    exact a_shift k (n - 1) (by omega)
