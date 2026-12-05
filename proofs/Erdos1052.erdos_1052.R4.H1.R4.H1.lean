import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R4.H1: the harmonic ceiling and the 3-adic count for the odd primes
-- that divide a unitary perfect number exactly once.
-- A unitary perfect number n is even: otherwise every factor 1 + p ^ a of the balance product 2 n is
-- even, so n has at most one prime factor, which the balance equation rules out. Dividing the balance
-- equation by n gives a product of the factors (1 + p ^ a) / p ^ a over the prime powers exactly
-- dividing n equal to 2; the factor of the prime 2 exceeds 1, so the product over the odd primes is
-- below 2, and the simple odd primes form a subproduct. The sum bound follows from
-- 1 + sum x <= prod (1 + x), and each simple prime p with p % 3 = 2 puts a factor 3 into 2 n.

namespace OMAStepE1052Harmonic

open Finset

theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hpos.ne'
  by_contra h2
  have hodd : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have heach : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h2 hp
    have hpo : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    obtain ⟨k, hk⟩ := hpo
    exact ⟨k + 1, by omega⟩
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ heach
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 4 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans hdvd
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hne : n.primeFactors.Nonempty := by
      rw [hp]
      exact Finset.singleton_nonempty p
    rw [hp, Finset.prod_singleton] at hbal hprod
    have hn1 : n = 1 := by omega
    rw [hn1, Nat.primeFactors_one] at hne
    exact Finset.not_nonempty_empty hne

theorem three_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hpos : 0 < n := hn.2
  have h2n : 2 * n ≠ 0 := by omega
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2) with hS
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprod : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p => 1 + p ^ n.factorization p) hsub
  have heach : ∀ p ∈ S, 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have h3 : p % 3 = 2 := hmem.2.2.2
    rw [hmem.2.2.1, pow_one]
    omega
  have hdvd : 3 ^ S.card ∣ 2 * n := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ heach).trans hprod
  have hle := (Nat.factorization_le_iff_dvd (by positivity) h2n).mpr hdvd 3
  rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply] at hle
  have h32 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  omega

theorem harmonic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ))) < 2 := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hpos.ne'
  have h2 := two_mem hn
  have hx : ∀ p ∈ n.primeFactors, (0 : ℚ) < (p : ℚ) ^ n.factorization p := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have hnat : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    rw [hprod]
    exact hbal
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hnat
  push_cast at hcast
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, ∀ p, f p =
      (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := ⟨_, fun p => rfl⟩
  have hPf : ∏ p ∈ n.primeFactors, f p = 2 := by
    simp only [hf]
    rw [Finset.prod_div_distrib, hcast, mul_div_assoc, div_self (Finset.prod_pos hx).ne', mul_one]
  have hf1 : ∀ p ∈ n.primeFactors, 1 ≤ f p := fun p hp => by
    rw [hf, le_div_iff₀ (hx p hp)]
    linarith
  have hf2 : 1 < f 2 := by
    rw [hf, lt_div_iff₀ (hx 2 h2)]
    linarith
  have hsplit := Finset.mul_prod_erase n.primeFactors f h2
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
      n.primeFactors.erase 2 := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hmem.2.1, hmem.1⟩
  have hle : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p ≤
      ∏ p ∈ n.primeFactors.erase 2, f p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (hf1 p (Finset.mem_filter.mp hp).1))
      (fun p hp _ => hf1 p (Finset.mem_of_mem_erase hp))
  have heq : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ)) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hmem := Finset.mem_filter.mp hp
    have hp0 : (p : ℚ) ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors hmem.1).pos
      positivity
    rw [hf, hmem.2.2, pow_one, eq_div_iff hp0, add_mul, one_div, inv_mul_cancel₀ hp0]
    ring
  have hpos' : 0 < ∏ p ∈ n.primeFactors.erase 2, f p :=
    Finset.prod_pos (fun p hp => zero_lt_one.trans_le (hf1 p (Finset.mem_of_mem_erase hp)))
  have hmul := mul_lt_mul_of_pos_right hf2 hpos'
  rw [heq]
  linarith

theorem one_add_sum_le (s : Finset ℕ) (g : ℕ → ℚ) (hg : ∀ i ∈ s, 0 ≤ g i) :
    1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hs : 0 ≤ ∑ i ∈ s, g i :=
      Finset.sum_nonneg (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg h0 hs, mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℚ) ≤ 1 + g a)]

end OMAStepE1052Harmonic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H1 := by
  intro n hn
  have hA := OMAStepE1052Harmonic.harmonic hn
  have hB : 1 + ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 : ℚ) / (p : ℚ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + (1 : ℚ) / (p : ℚ)) :=
    OMAStepE1052Harmonic.one_add_sum_le _ (fun p => (1 : ℚ) / (p : ℚ)) (fun i _ => by positivity)
  exact ⟨hA, by linarith, OMAStepE1052Harmonic.three_adic hn⟩
