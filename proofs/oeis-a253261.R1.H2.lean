import OMAReductions.R_oeis_a253261_R1

theorem OMA.solution : OMA.R_oeis_a253261_R1.H2 := by
  intro p b d hp hodd hb1 hbp hd1 hall
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 0 < p ^ 2 := by positivity
  set L := Nat.digits b (p ^ 2) with hL
  have hLne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hpos.ne'
  have hrep : L = List.replicate L.length d := List.eq_replicate_iff.2 ⟨rfl, hall⟩
  have hdlt : d < b := Nat.digits_lt_base hb1 (hall _ (List.getLast_mem hLne) ▸ List.getLast_mem hLne)
  have hd0 : d ≠ 0 := by
    have hne' : Nat.digits b (p ^ 2) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hpos.ne'
    have h := Nat.getLast_digit_ne_zero b hpos.ne'
    rwa [hall _ (List.getLast_mem hne')] at h
  have hof : ∀ k : ℕ, Nat.ofDigits b (List.replicate k d) = d * Nat.ofDigits b (List.replicate k 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp only [List.replicate_succ, Nat.ofDigits_cons, ih]; ring
  have hval : p ^ 2 = d * Nat.ofDigits b (List.replicate L.length 1) := by
    conv_lhs => rw [← Nat.ofDigits_digits b (p ^ 2)]
    rw [← hL, hrep, List.length_replicate, hof]
  have hdvd : d ∣ p ^ 2 := ⟨_, hval⟩
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  interval_cases i
  · simp at hd1
  · -- d = p, so the repunit equals p
    have hR : Nat.ofDigits b (List.replicate L.length 1) = p := by
      have : p * p = p * Nat.ofDigits b (List.replicate L.length 1) := by rw [← pow_two, hval, pow_one]
      exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
    have hk : 1 ≤ L.length := List.length_pos_iff.2 hLne
    obtain ⟨k, hk'⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
    rw [hk', List.replicate_succ, Nat.ofDigits_cons] at hR
    rcases k with _ | k
    · simp at hR; omega
    · have : 1 ≤ Nat.ofDigits b (List.replicate (k + 1) 1) := by
        rw [List.replicate_succ, Nat.ofDigits_cons]; omega
      have : b ≤ b * Nat.ofDigits b (List.replicate (k + 1) 1) := Nat.le_mul_of_pos_right b this
      simp only [pow_one] at hdlt
      omega
  · omega
