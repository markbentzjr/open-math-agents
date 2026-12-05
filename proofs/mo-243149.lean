import OMAStatements.S_mo_243149

open OMA.S_mo_243149

theorem OMA.solution : type_of% @OMA.S_mo_243149.main := by
  constructor
  · intro s
    rw [sigma, Nat.sum_divisors_prime_pow Nat.prime_two]
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 0 < (2 : ℕ)^s := by positivity
      omega
  · unfold sigma
    decide +kernel