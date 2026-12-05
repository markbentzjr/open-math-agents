import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

/-!
# Scratch proofs for Erdos1052.R2.H1.R1.H1.R2.H2.{R2, R3} H1 and H2
-/

namespace Scratch1052R2H1R1H1R2H2

open scoped BigOperators

private lemma add_one_dvd_pow_odd_add_one (x k : ℕ) :
    x + 1 ∣ x ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq2 : x ^ (2 * (k + 1) + 1) + 1 + (x + 1) * x =
        x ^ 2 * (x ^ (2 * k + 1) + 1) + (x + 1) := by ring
    have hd1 : x + 1 ∣ x ^ 2 * (x ^ (2 * k + 1) + 1) + (x + 1) :=
      dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl
    rw [← hEq2] at hd1
    exact (Nat.dvd_add_left (dvd_mul_right (x + 1) x)).mp hd1

theorem r2_h1 :
    ∀ a : ℕ, 4 ≤ a → 1 < ordCompl[2] a →
      3 ≤ ordCompl[2] a ∧ Odd (ordCompl[2] a) ∧
      (2 ^ (2 ^ a.factorization 2) + 1) ∣ (2 ^ a + 1) ∧
      Odd ((2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)) := by
  intro a ha hm1
  have ha0 : a ≠ 0 := by omega
  have hnot2 : ¬ 2 ∣ ordCompl[2] a := Nat.not_dvd_ordCompl Nat.prime_two ha0
  have hodd_m : Odd (ordCompl[2] a) := Nat.odd_iff.mpr (by omega)
  have hm3 : 3 ≤ ordCompl[2] a := by
    rcases hodd_m with ⟨k, hk⟩
    omega
  obtain ⟨k, hk⟩ := hodd_m
  have hfac : 2 ^ a.factorization 2 * ordCompl[2] a = a :=
    Nat.ordProj_mul_ordCompl_eq_self a 2
  have hdvd : (2 ^ (2 ^ a.factorization 2) + 1) ∣ (2 ^ a + 1) := by
    have h0 := add_one_dvd_pow_odd_add_one (2 ^ (2 ^ a.factorization 2)) k
    rw [← pow_mul, ← hk, hfac] at h0
    exact h0
  have h2a_odd : Odd (2 ^ a + 1) := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    rcases h2 with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have hq_odd : Odd ((2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)) := by
    have hmul := Nat.mul_div_cancel' hdvd
    rw [← hmul] at h2a_odd
    exact (Nat.odd_mul.mp h2a_odd).2
  exact ⟨hm3, ⟨k, hk⟩, hdvd, hq_odd⟩

private lemma prod_odd_of_forall_odd_fn {S : Finset ℕ} {f : ℕ → ℕ} (h : ∀ q ∈ S, Odd (f q)) :
    Odd (∏ q ∈ S, f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem r2_h2 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let c := ∏ p ∈ R, p ^ n.factorization p
      Odd c ∧ ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p := by
  intro n _ R c
  have hR : ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpf, hp2, hne1⟩ := Finset.mem_filter.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hfac1 : 1 ≤ n.factorization p := by
      have hne0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpf)
      omega
    exact ⟨hpP, hp3, by omega⟩
  have hcodd : Odd c := prod_odd_of_forall_odd_fn (f := fun p => p ^ n.factorization p) fun p hp => by
    obtain ⟨hpP, hp3, _⟩ := hR p hp
    exact (hpP.odd_of_ne_two (by omega)).pow
  exact ⟨hcodd, hR⟩

private lemma gcd_prod_prime_pow (R : Finset ℕ) (f : ℕ → ℕ) (hR : ∀ p ∈ R, p.Prime) (Q : ℕ) :
    Nat.gcd (∏ p ∈ R, p ^ f p) Q = ∏ p ∈ R, Nat.gcd (p ^ f p) Q := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hpP : p.Prime := hR p (Finset.mem_insert_self _ _)
    have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ T, q ^ f q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hqP : q.Prime := hR q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((Nat.coprime_primes hpP hqP).mpr hne).pow _ _
    rw [Nat.gcd_comm, hcop.gcd_mul, Nat.gcd_comm, Nat.gcd_comm Q,
      ih fun q hq => hR q (Finset.mem_insert_of_mem hq)]

theorem r3_h1 :
    ∀ n Q : ℕ,
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      Nat.gcd (∏ p ∈ R, p ^ n.factorization p) Q =
        ∏ p ∈ R, Nat.gcd (p ^ n.factorization p) Q := by
  intro n Q R
  exact gcd_prod_prime_pow R (fun p => n.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) Q

theorem r3_h2 :
    ∀ a : ℕ, 4 ≤ a → 1 < ordCompl[2] a →
      5 ≤ a ∧ 3 ≤ (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1) := by
  intro a ha hm1
  have ha5 : 5 ≤ a := by
    have hne4 : a ≠ 4 := fun h => by
      subst h
      have hfac4 : (4 : ℕ).factorization 2 = 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same]
      have hoc4 : ordCompl[2] 4 = 1 := by
        show 4 / 2 ^ (4 : ℕ).factorization 2 = 1
        rw [hfac4]; decide
      omega
    omega
  obtain ⟨hm3, _, hdvd, _⟩ := r2_h1 a ha hm1
  let s := a.factorization 2
  let x := 2 ^ (2 ^ s)
  have hx2 : 2 ≤ x := by
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  have hfac : 2 ^ s * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hpow_ge : x ^ 3 ≤ 2 ^ a := by
    rw [← hfac, pow_mul]
    exact Nat.pow_le_pow_right (by omega : 0 < x) hm3
  have h3x : 3 * (x + 1) ≤ x ^ 3 + 1 := by
    have hxx : 4 ≤ x * x := by nlinarith
    have hx3 : x ^ 3 = x * (x * x) := by ring
    nlinarith
  have hle : 3 * (x + 1) ≤ 2 ^ a + 1 := by omega
  have hmul : (x + 1) * ((2 ^ a + 1) / (x + 1)) = 2 ^ a + 1 := Nat.mul_div_cancel' hdvd
  have hq3 : 3 ≤ (2 ^ a + 1) / (x + 1) := by nlinarith
  exact ⟨ha5, hq3⟩

end Scratch1052R2H1R1H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H1 := Scratch1052R2H1R1H1R2H2.r3_h1
