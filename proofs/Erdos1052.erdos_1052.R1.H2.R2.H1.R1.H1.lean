import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1

-- Problem: Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H1
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H1 := by
  intro n hn hnsq
  have hn0 : n ≠ 0 := hn.2.ne'
  set a := padicValNat 2 n
  have hdvd : 2 ^ a ∣ n := pow_padicValNat_dvd
  set m := n / 2 ^ a
  have hm0 : m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hn.2 hdvd) (by positivity)).ne'
  have hm_not_sq : ∃ r : ℕ, 2 ≤ m.factorization r := by
    by_contra hall
    push Not at hall
    apply hnsq
    exact (Nat.squarefree_iff_factorization_le_one hm0).mpr fun r => by
      have := hall r; omega
  obtain ⟨r, hr2⟩ := hm_not_sq
  have hm_fac2 : m.factorization 2 = 0 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_def n Nat.prime_two]
    omega
  have hr_ne2 : r ≠ 2 := by
    rintro rfl; omega
  have hm_dvd_n : m ∣ n := Nat.div_dvd_of_dvd hdvd
  have hle : m.factorization r ≤ n.factorization r :=
    (Nat.factorization_le_iff_dvd hm0 hn0).mpr hm_dvd_n r
  have hr_mem : r ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  exact ⟨r, hr_mem, hr_ne2, by omega⟩
