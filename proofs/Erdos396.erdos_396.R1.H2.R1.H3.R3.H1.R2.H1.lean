import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2.H1 := by
  intro p n L hp hn hd
  have hpow_le : p ^ L ≤ 2 * n := by
    have hle : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd
    omega
  have hL_log : L ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpow_le
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hd
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have htwo : 2 ≤ p ^ j := hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
    have hmod : n % p ^ j < p ^ j := Nat.mod_lt n hpos
    have hz : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdj
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ j)] at hz
    have hrem : n % p ^ j + 1 = p ^ j := by
      by_contra hne
      have hlt : n % p ^ j + 1 < p ^ j := by omega
      rw [Nat.mod_eq_of_lt hlt] at hz
      exact Nat.succ_ne_zero _ hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjL.trans hL_log⟩, by omega⟩
  simpa using Finset.card_le_card hsub
