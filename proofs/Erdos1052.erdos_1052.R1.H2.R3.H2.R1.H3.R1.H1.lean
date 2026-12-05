import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1

/-! Lower bound on the sum of 2-adic valuations of `1 + p ^ e p` over odd primes. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1.H1 := by
  intro P e hP
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpr, hne2⟩ := hP p hp
  have hodd : Odd p := hpr.odd_of_ne_two hne2
  have hodd_pow : Odd (p ^ e p) := hodd.pow
  have h2dvd : 2 ∣ 1 + p ^ e p := by
    obtain ⟨k, hk⟩ := hodd_pow
    exact ⟨k + 1, by omega⟩
  exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2dvd
