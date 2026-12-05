import OMAStatements.S_oeis_a144642

-- Same counterexample and obstruction as the first proof: n = 3970902, and for each Fibonacci number F up to n
-- the number 8 (n - F) + 1 = 8 x^2 + (2 y + 1)^2 has a prime factor p = 5 or 7 mod 8 to the first power only,
-- while -2 is not a square mod p. The 34 cases are one decidable statement, and the descent step is
-- legendreSym.prime_dvd_of_eq_neg_one.

theorem OMA.solution : type_of% @OMA.S_oeis_a144642.main := fun H => by
  obtain ⟨x, y, m, h⟩ := H 3970902 (by norm_num)
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have hm : m < 34 := by
    by_contra k
    have := Nat.fib_mono (by omega : 34 ≤ m)
    norm_num at this
    omega
  obtain ⟨p, hp, h8, hd, hn⟩ := (by decide : ∀ m < 34, ∃ p ∈ [5, 7, 13, 23, 29, 31, 37, 53, 61, 151, 461, 701, 733, 2543, 2879, 30869],
    (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ 8 * (3970902 - Nat.fib m) + 1 ∧ ¬ p ^ 2 ∣ 8 * (3970902 - Nat.fib m) + 1) m hm
  have := Fact.mk ((by norm_num : ∀ p ∈ [5, 7, 13, 23, 29, 31, 37, 53, 61, 151, 461, 701, 733, 2543, 2879, 30869], Nat.Prime p) p hp)
  have e : 2 * (2 * x) ^ 2 + (2 * y + 1) ^ 2 = 8 * (3970902 - Nat.fib m) + 1 := by
    have : (2 * y + 1) ^ 2 = 4 * (y * (y + 1)) + 1 := by ring
    have : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
    omega
  rw [← e] at hd hn
  obtain ⟨c, hc⟩ := hd
  obtain ⟨a, b⟩ := legendreSym.prime_dvd_of_eq_neg_one (p := p) (a := -2) ((legendreSym.eq_neg_one_iff p).2 (by
    rw [show ((-2 : ℤ) : ZMod p) = -2 by norm_num, ZMod.exists_sq_eq_neg_two_iff (by rintro rfl; omega)]; omega))
    (x := (2 * y + 1 : ℕ)) (y := (2 * x : ℕ)) ⟨c, by push_cast; zify at hc; linear_combination hc⟩
  exact hn (((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 b) 2).mul_left 2).add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 a) 2))
