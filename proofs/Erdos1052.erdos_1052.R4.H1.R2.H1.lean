import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2

/- The balance equation `∏ (1 + p ^ a) = 2 n` (`balance_eq` of reduction R4) has an even factor
`1 + p ^ a` for each odd prime `p ∣ n`, so `2 ^ #(odd primes) ∣ 2 n` and the count is at most
`v_2(2 n) = v_2(n) + 1`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H1 := by
  intro n h
  have hn : n ≠ 0 := h.2.ne'
  set S := n.primeFactors.filter (fun p => p ≠ 2) with hS
  have hdvd : 2 ^ S.card ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    simp only [hS, Finset.mem_filter] at hp
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hp.1).eq_two_or_odd'.resolve_left hp.2
    exact even_iff_two_dvd.mp (odd_one.add_odd (hodd.pow))
  have h2n : padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
    rw [padicValNat.mul (by norm_num) hn, padicValNat.self (by norm_num)]
    ring
  rw [← h2n]
  exact (padicValNat_dvd_iff_le (by omega)).mp hdvd

-- re-run check now that the split has merged
