import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro p k n hp hkn hdvd
  have hfac : ∀ m : ℕ, (Nat.factorial m).factorization p =
      ∑ i ∈ Finset.range m, (i + 1).factorization p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
        Finsupp.coe_add, Pi.add_apply, Nat.add_comm]
  have hval : ∀ i : ℕ, i ≤ k → (n - i).factorization p = (i + 1).factorization p := by
    intro i hik
    have hilt : i + 1 < p ^ (k + 1) := by
      have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_pow_self (by norm_num)
      have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
      omega
    have hb_lt : (i + 1).factorization p < k + 1 := by
      by_contra hge
      have hd : p ^ (k + 1) ∣ i + 1 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
      omega
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) := by
      rw [hsum]
      exact (pow_dvd_pow p (by omega)).trans hdvd
    have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) := by
      rw [hsum]
      exact (pow_dvd_pow p (by omega)).trans hdvd
    have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
      (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
    have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
    have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
      by_contra hgt
      have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
        (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
      have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
      omega
    exact le_antisymm hle2 hle1
  have hsmall : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ k + 1 := by
    have hsum_eq : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
        ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p :=
      Finset.sum_congr rfl (fun i hi => hval i (by rw [Finset.mem_range] at hi; omega))
    rw [hsum_eq, ← hfac (k + 1)]
    exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self (k + 1) (p - 1))
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e]
  exact hsmall

