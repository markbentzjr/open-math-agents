import OMAStatements.S_oeis_a281627
import Mathlib

/-!
OEIS A281627. If `σ(φ(k))` is prime then `k > 2`, so `n = φ(k)` is even and positive; write
`n = 2 ^ e * m` with `m` odd and `e ≥ 1`. Then `σ(n) = σ(2 ^ e) σ(m) = (2 ^ (e + 1) - 1) σ(m)` with
first factor at least 3, so primality forces `σ(m) = 1`, i.e. `m = 1`, and the prime is
`2 ^ (e + 1) - 1`. Conversely `σ(φ(2 ^ m)) = σ(2 ^ (m - 1)) = 2 ^ m - 1`.
-/

namespace OMA.A281627

open ArithmeticFunction

lemma geom_two (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma sigma_two_pow (e : ℕ) : sigma 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  exact geom_two (e + 1)

lemma sigma_ge (m : ℕ) (hm : 2 ≤ m) : m + 1 ≤ sigma 1 m := by
  rw [sigma_one_apply]
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨dvd_rfl, by omega⟩
  calc m + 1 = ∑ d ∈ ({1, m} : Finset ℕ), d := by
        rw [Finset.sum_pair (show (1 : ℕ) ≠ m by omega)]; omega
    _ ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub

end OMA.A281627

open ArithmeticFunction OMA.A281627 in
theorem OMA.solution : type_of% @OMA.S_oeis_a281627.main := by
  have h0 : sigma 1 0 = 0 := ArithmeticFunction.map_zero
  have h11 : sigma 1 1 = 1 := isMultiplicative_sigma.map_one
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, k, hk⟩
    refine ⟨hq, ?_⟩
    rcases Nat.lt_or_ge 2 k with hk2 | hk2
    · have heven : Even (Nat.totient k) := Nat.totient_even hk2
      have hpos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
      obtain ⟨e, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hpos)
      have he : e ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hn
        rw [hn] at heven
        exact (Nat.not_even_iff_odd.mpr hm) heven
      have hcop : Nat.Coprime (2 ^ e) m := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hm)
      have hmul : sigma 1 (Nat.totient k) = sigma 1 (2 ^ e) * sigma 1 m := by
        rw [hn]; exact isMultiplicative_sigma.map_mul_of_coprime hcop
      have h2 := sigma_two_pow e
      by_cases hm1 : m = 1
      · subst hm1
        refine ⟨e + 1, ?_⟩
        rw [← hk, hmul, h11, mul_one]
        omega
      · exfalso
        have hm3 : 2 ≤ m := by rcases hm with ⟨t, ht⟩; omega
        have hs := sigma_ge m hm3
        have he1 : 4 ≤ 2 ^ (e + 1) := by
          obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (e' + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [← hk, hmul] at hq
        exact Nat.not_prime_mul (by omega) (by omega) hq
    · exfalso
      interval_cases k
      · rw [Nat.totient_zero, h0] at hk; subst hk; exact Nat.not_prime_zero hq
      · rw [Nat.totient_one, h11] at hk; subst hk; exact Nat.not_prime_one hq
      · rw [Nat.totient_two, h11] at hk; subst hk; exact Nat.not_prime_one hq
  · rintro ⟨hq, m, hm⟩
    refine ⟨hq, 2 ^ m, ?_⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
      subst hm
      exact Nat.not_prime_zero hq
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    have e1 : 2 ^ (t + 1 - 1) * (2 - 1) = 2 ^ t := by simp
    rw [e1]
    have := sigma_two_pow t
    omega
