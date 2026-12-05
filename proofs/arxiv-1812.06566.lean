import OMAStatements.S_arxiv_1812_06566
import Mathlib

-- Problem arxiv-1812.06566: a primary pseudoperfect number K (K > 1 and 1/K + sum over primes p | K of 1/p = 1)
-- that is divisible by 6 satisfies K = 6 mod 36.
-- Upstream: statements/arxiv-1812.06566.lean (declaration OMA.S_arxiv_1812_06566.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Multiplying by K gives 1 + sum over primes p | K of K/p = K in the natural numbers. Write K = 6 j.
-- The terms for p = 2 and p = 3 are 3 j and 2 j; every other prime p | K is coprime to 6, so 6 divides K/p.
-- Hence 1 + 3 j + 2 j + 6 t = 6 j for some t, i.e. j = 1 + 6 t and K = 6 + 36 t.

open OMA.S_arxiv_1812_06566

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06566.main := by
  intro K hK h6
  obtain ⟨hK1, hsum⟩ := hK
  obtain ⟨j, rfl⟩ := h6
  have hK0 : 6 * j ≠ 0 := by omega
  have hKq : ((6 * j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hK0
  have e1 : ((6 * j : ℕ) : ℚ) * ((1 : ℚ) / ((6 * j : ℕ) : ℚ) + ∑ p ∈ (6 * j).primeFactors, (1 : ℚ) / p) =
      ((6 * j : ℕ) : ℚ) := by
    rw [hsum, mul_one]
  rw [mul_add, mul_one_div_cancel hKq, Finset.mul_sum] at e1
  have hterm : ∀ p ∈ (6 * j).primeFactors,
      ((6 * j : ℕ) : ℚ) * ((1 : ℚ) / p) = (((6 * j) / p : ℕ) : ℚ) := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    rw [Nat.cast_div hp'.2.1 (by exact_mod_cast hp'.1.ne_zero)]
    ring
  rw [Finset.sum_congr rfl hterm] at e1
  have hnat : 1 + ∑ p ∈ (6 * j).primeFactors, (6 * j) / p = 6 * j := by exact_mod_cast e1
  have h2 : 2 ∈ (6 * j).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by norm_num : 2 ∣ 6).mul_right j, hK0⟩
  have h3 : 3 ∈ ((6 * j).primeFactors).erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 6).mul_right j, hK0⟩⟩
  have s1 : ∑ p ∈ (6 * j).primeFactors, (6 * j) / p =
      (6 * j) / 2 + ∑ p ∈ ((6 * j).primeFactors).erase 2, (6 * j) / p :=
    (Finset.add_sum_erase (6 * j).primeFactors (fun p => (6 * j) / p) h2).symm
  have s2 : ∑ p ∈ ((6 * j).primeFactors).erase 2, (6 * j) / p =
      (6 * j) / 3 + ∑ p ∈ (((6 * j).primeFactors).erase 2).erase 3, (6 * j) / p :=
    (Finset.add_sum_erase (((6 * j).primeFactors).erase 2) (fun p => (6 * j) / p) h3).symm
  have hrest : 6 ∣ ∑ p ∈ (((6 * j).primeFactors).erase 2).erase 3, (6 * j) / p := by
    refine Finset.dvd_sum (fun p hp => ?_)
    have hp3 := Finset.ne_of_mem_erase hp
    have hp2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hpp := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hcop : Nat.Coprime 6 p := by
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp.1).mpr (fun hd => ?_))
      have hd' : p ∣ 2 * 3 := hd
      rcases (Nat.Prime.dvd_mul hpp.1).mp hd' with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp.1 Nat.prime_two).mp h)
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp.1 Nat.prime_three).mp h)
    have hmul : (6 * j) / p * p = 6 * j := Nat.div_mul_cancel hpp.2.1
    have hdvd : 6 ∣ (6 * j) / p * p := by
      rw [hmul]
      exact Dvd.intro j rfl
    exact hcop.dvd_of_dvd_mul_right hdvd
  obtain ⟨t, ht⟩ := hrest
  rw [s1, s2, ht] at hnat
  show (6 * j) % 36 = 6 % 36
  omega
