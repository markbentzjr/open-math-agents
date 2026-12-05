import OMAStatements.S_oeis_a348889

theorem pf486 : (486 : ℕ).primeFactors = {2, 3} := by
  rw [show (486 : ℕ) = 2 * 3 ^ 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow _ (by norm_num), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

theorem pf6 : (6 : ℕ).primeFactors = {2, 3} := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

theorem pf18 : (18 : ℕ).primeFactors = {2, 3} := by
  rw [show (18 : ℕ) = 2 * 3 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow _ (by norm_num), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a348889.main := by
  refine ⟨22, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [show (2 : ℕ) ^ 2 + 2 = 6 by norm_num, show (22 : ℕ) ^ 2 + 2 = 486 by norm_num, pf6, pf486]
  · rw [show (4 : ℕ) ^ 2 + 2 = 18 by norm_num, show (22 : ℕ) ^ 2 + 2 = 486 by norm_num, pf18, pf486]
