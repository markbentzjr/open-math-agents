import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H1: for a unitary perfect number n = 2^a m
-- with m odd, the 2-adic valuations of the factors 1 + p^(a_p) over the odd primes p of n
-- add up to exactly a + 1.

namespace OMA.Helpers

-- The unitary factor 1 + 2^e of the prime 2 is odd once e is positive.
theorem dyadic1052_two_factor_odd {e : ℕ} (he : 0 < e) :
    (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
  have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2).mp hd
  omega

-- Over all primes of a unitary perfect number n, the 2-adic valuations of the
-- factors 1 + p^(a_p) add up to the 2-adic valuation of 2 n.
theorem dyadic1052_total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← Nat.factorization_prod_apply (fun p _ => by omega), hsum,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self]
  omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1.H1 := by
  intro n hn
  rw [← OMA.Helpers.dyadic1052_total hn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with h
  · rfl
  · have hp2 : p = 2 := not_not.mp h
    subst hp2
    have he : 0 < n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact (OMA.Helpers.dyadic1052_two_factor_odd he).symm
-- Re-run after the statement or reduction merged upstream.
