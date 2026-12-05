import FormalConjectures.ErdosProblems.«291»

open Erdos291 Finset

theorem OMA.solution : type_of% @Erdos291.erdos_291.parts.ii := by
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨q, hq⟩ : ∃ q, q = 3 ^ (b + 1) := ⟨_, rfl⟩
  have h0 : 0 < q := by rw [hq]; positivity
  have hn : 2 * q ∈ Icc 1 (2 * q) := mem_Icc.2 ⟨by omega, le_rfl⟩
  have hqs : q ∈ Icc 1 (2 * q) := mem_Icc.2 ⟨h0, by omega⟩
  have hnM : 2 * q ∣ L (2 * q) := Finset.dvd_lcm (f := id) hn
  have hqM : q ∣ L (2 * q) := Finset.dvd_lcm (f := id) hqs
  have h3M : 3 ∣ L (2 * q) := dvd_trans (hq ▸ dvd_pow_self 3 (by omega)) hqM
  have hM : L (2 * q) ≠ 0 := lcm_ne_zero_iff.mpr fun k hk => Nat.ne_of_gt (mem_Icc.1 hk).1
  have h3a : 3 ∣ a (2 * q) := by
    unfold a
    rw [← sum_sdiff (show {q, 2 * q} ⊆ Icc 1 (2 * q) by simp [subset_iff]; omega),
      sum_pair (by omega)]
    refine dvd_add (Finset.dvd_sum fun k hk => ?_) ?_
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, not_or] at hk
      by_contra h
      have hkM : k ∣ L (2 * q) := Finset.dvd_lcm (f := id) (mem_Icc.2 hk.1)
      obtain ⟨j, hj⟩ := (hq ▸ (Nat.prime_three.coprime_iff_not_dvd.2 h).pow_left (b + 1) : Nat.Coprime q _).dvd_mul_right.1
        (by simpa [Nat.mul_div_cancel' hkM] using hqM : q ∣ k * (L (2 * q) / k))
      have : j ≤ 2 := by nlinarith
      interval_cases j <;> simp_all [Nat.mul_comm]
    · obtain ⟨u, hu⟩ := hnM
      rw [hu, Nat.mul_div_cancel_left _ (by omega), show 2 * q * u = q * (2 * u) by ring,
        Nat.mul_div_cancel_left _ h0]
      exact ⟨u, by omega⟩
  exact ⟨2 * q, lt_of_lt_of_le (by decide : 1 < 3)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hM)) (Nat.dvd_gcd h3a h3M)), by
    have : b < 3 ^ b := Nat.lt_pow_self (by decide)
    rw [pow_succ] at hq; omega⟩
