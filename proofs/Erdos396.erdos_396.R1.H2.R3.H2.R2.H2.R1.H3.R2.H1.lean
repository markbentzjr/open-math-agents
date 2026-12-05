import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2.H1 := by
  intro p L n hp hn hdvd
  have hp1 : 1 < p := hp.one_lt
  have hmodpow : ∀ m : ℕ, p ^ m ∣ n + 1 → n % p ^ m = p ^ m - 1 := by
    intro m hm
    have hq : 0 < p ^ m := pow_pos hp.pos m
    have hle : p ^ m ≤ n + 1 := Nat.le_of_dvd (by omega) hm
    obtain ⟨c, hc⟩ := hm
    rcases c with _ | d
    · simp at hc
    · rw [mul_add, mul_one] at hc
      have e : n = (p ^ m - 1) + p ^ m * d := by omega
      rw [e, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hdj : p ^ (i + 1) ∣ n + 1 := dvd_trans (pow_dvd_pow p hj.2) hdvd
    have hdi : p ^ i ∣ n + 1 := dvd_trans (pow_dvd_pow p (Nat.le_succ i)) hdj
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    have hpow : p ^ (i + 1) = p ^ i * p := pow_succ p i
    have hlt : p ^ i < p ^ (i + 1) := Nat.pow_lt_pow_succ hp1
    have hle : p ^ (i + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) hdj
    have h1 := hmodpow (i + 1) hdj
    have h2 := hmodpow i hdi
    have hr : (n / p ^ i) % p < p := Nat.mod_lt _ hp.pos
    have hm : n % (p ^ i * p) = n % p ^ i + p ^ i * (n / p ^ i % p) := Nat.mod_mul
    rw [← hpow, h1, h2] at hm
    have hdig : n / p ^ i % p = p - 1 := by
      have e1 : p ^ i * p = p ^ i * (n / p ^ i % p + 1) := by
        rw [← hpow]
        have : p ^ i * (n / p ^ i % p + 1) = p ^ i * (n / p ^ i % p) + p ^ i := by ring
        omega
      have := Nat.eq_of_mul_eq_mul_left hpi e1
      omega
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : i ≤ Nat.log p n := Nat.le_log_of_pow_le hp1 (by omega)
      omega
    · rw [Nat.add_sub_cancel, hdig]
      omega
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
