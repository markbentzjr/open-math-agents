import OMAReductions.R_mo_417511_R1

-- Step mo-417511.R1.H1: hypothesis H1 of reduction mo-417511.R1
-- Credit: @Value-DD
-- H1 := ∀ n : ℕ, 4 ≤ n → Even n → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

/-- `φ(2k) ≤ k`. -/
theorem mo417511_totient_two_mul_le (k : ℕ) : (2 * k).totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      have h2 : (2 * (j + j)).totient = 2 * (2 * j).totient := by
        rw [show j + j = 2 * j by ring]
        exact Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 j)
      have := ih j (by omega)
      omega
    · have hc : Nat.Coprime 2 k := (Nat.coprime_two_left).2 hodd
      rw [Nat.totient_mul hc, Nat.totient_two, one_mul]
      exact Nat.totient_le k

theorem OMA.solution : OMA.R_mo_417511_R1.H1 := by
  intro n hn ⟨k, hk⟩
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hpn : p ≠ n := by
    rintro rfl
    have := hp.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩
    omega
  refine ⟨p, hp.one_lt.le, by omega, ?_⟩
  rw [Nat.totient_prime hp, show n = 2 * k by omega]
  have := mo417511_totient_two_mul_le k
  omega
