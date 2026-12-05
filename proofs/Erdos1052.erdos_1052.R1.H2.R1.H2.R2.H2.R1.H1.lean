import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R1.H1: if an odd simple prime r divided both 1+p and 1+q for distinct simple primes p, q of n, then r^2 would divide sigma*(n) = 2n (prod_eq_two_mul of reduction Erdos1052.erdos_1052.R1), hence n, contradicting that r is simple.

namespace OMA.P_Erdos1052_simplechild2

theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
  n.factorization p = 1 → n.factorization q = 1 →
  ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r ∣ 1+p → ¬r ∣ 1+q := by
  intro n hn p hpn q hqn hne hp1 hq1 r hrn hr2 hr1 hrp hrq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hrn
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hqm : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hqn⟩
  have h1 : (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hpn]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqm)
  rw [hp1, hq1, pow_one, pow_one] at h1
  have h2 : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hrp hrq).trans h1
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hrp' Nat.prime_two).2 hr2)
  have h3 : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
  have h4 := (Nat.Prime.pow_dvd_iff_le_factorization hrp' hn0).mp h3
  omega

end OMA.P_Erdos1052_simplechild2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1.H1 :=
  OMA.P_Erdos1052_simplechild2.step
