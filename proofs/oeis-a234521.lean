import OMAStatements.S_oeis_a234521

/-!
The number 3 is highly abundant, whereas 4 is earlier in the order that defines
A234519. Its normalized divisor sum is larger because 4 to the fourth power
is smaller than 7 cubed.

Sources: https://oeis.org/A234521 and https://oeis.org/A002093
-/

open OMA.S_oeis_a234521

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234521.main) := by
  intro h
  have s1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have s2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have s3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have s4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
  have h3 : HighlyAbundant 3 := by
    refine ⟨by decide, ?_⟩
    intro m hm hm3
    have hsmall : m = 1 ∨ m = 2 := by omega
    rcases hsmall with rfl | rfl
    · rw [s1, s3]
      decide
    · rw [s2, s3]
      decide
  have hk : k 3 < k 4 := by
    unfold k
    rw [s3, s4]
    change (4 : ℝ) ^ ((1 : ℝ) / 3) < (7 : ℝ) ^ ((1 : ℝ) / 4)
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    have hpow := Real.log_lt_log (show 0 < (4 : ℝ)^4 by norm_num)
      (show (4 : ℝ)^4 < (7 : ℝ)^3 by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    rw [Real.log_rpow (by norm_num : 0 < (4 : ℝ)),
      Real.log_rpow (by norm_num : 0 < (7 : ℝ))]
    norm_num at hpow
    linarith
  exact (by decide : ¬ 4 < 3) ((h 3 h3).2 4 (by decide) hk)
