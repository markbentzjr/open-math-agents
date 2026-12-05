import OMAStatements.S_mo_439170
import Mathlib

open OMA.S_mo_439170

theorem pf_p (p : ℕ) (hp : p.Prime) : oddPrimes p = ({p} : Finset ℕ).erase 2 := by
  unfold oddPrimes; rw [hp.primeFactors]

theorem pf_pk (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : oddPrimes (p ^ k) = ({p} : Finset ℕ).erase 2 := by
  unfold oddPrimes; rw [Nat.primeFactors_prime_pow hk hp]

theorem pf_2kq (k q : ℕ) (hq : q.Prime) (hk : k ≠ 0) :
    oddPrimes (2 ^ k * q) = (({2} : Finset ℕ) ∪ {q}).erase 2 := by
  unfold oddPrimes
  rw [Nat.primeFactors_mul (by positivity) hq.ne_zero, Nat.primeFactors_prime_pow hk Nat.prime_two,
    hq.primeFactors]

theorem OMA.solution : type_of% @OMA.S_mo_439170.main := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  refine ⟨⟨by norm_num, ?_, ?_, ?_⟩, ⟨by norm_num, ?_, ?_, ?_⟩, ⟨by norm_num, ?_, ?_, ?_⟩,
    ⟨by norm_num, ?_, ?_, ?_⟩⟩
  · rw [pf_p 7 h7]; decide
  · rw [pf_pk 13 2 h13 (by norm_num)]; decide
  · rw [pf_2kq 4 11 h11 (by norm_num)]; decide
  · rw [pf_pk 3 2 h3 (by norm_num)]; decide
  · rw [pf_2kq 4 7 h7 (by norm_num)]; decide
  · rw [pf_pk 11 2 h11 (by norm_num)]; decide
  · rw [pf_2kq 4 3 h3 (by norm_num)]; decide
  · rw [pf_pk 11 2 h11 (by norm_num)]; decide
  · rw [pf_pk 13 2 h13 (by norm_num)]; decide
  · rw [pf_pk 5 3 h5 (by norm_num)]; decide
  · rw [pf_2kq 2 11 h11 (by norm_num)]; decide
  · rw [pf_pk 13 2 h13 (by norm_num)]; decide
