import OMAStatements.S_oeis_a057663
import Mathlib

-- If k + 2^k = p * q is composite with p its least prime factor, then q ≥ k and
-- φ(p q) + q ≤ p q, which contradicts φ(k + 2^k) = φ(k) + 2^k.

open Finset

theorem g {p q : ℕ} (hp : 1 < p) : (p * q).totient + q ≤ p * q := by
  have := card_filter_add_card_filter_not (fun i => (p * q).Coprime i) (s := range (p * q))
  rw [← Nat.totient_eq_card_coprime, card_range] at this
  have h : #(range q) ≤ #{i ∈ range (p * q) | ¬ (p * q).Coprime i} :=
    card_le_card_of_injOn (p * ·) (fun i hi => mem_filter.2 ⟨mem_range.2
      (Nat.mul_lt_mul_of_pos_left (mem_range.1 hi) (by omega)),
      Nat.not_coprime_of_dvd_of_dvd hp (dvd_mul_right p q) (dvd_mul_right p i)⟩)
      fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [card_range] at h
  omega

theorem s : ∀ k, k ^ 2 ≤ k + 2 ^ k
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by nlinarith [s (k + 3), pow_succ 2 (k + 3)]

theorem OMA.solution : type_of% @OMA.S_oeis_a057663.main := fun k hk => by
  have := Nat.one_le_two_pow (n := k)
  refine ⟨fun he => ?_, fun ⟨h1, h2⟩ => by rw [Nat.totient_prime h1, Nat.totient_prime h2]; omega⟩
  have hp : (k + 2 ^ k).Prime := by
    by_contra c
    have h1 := Nat.minFac_prime (by omega : k + 2 ^ k ≠ 1)
    have h2 := Nat.mul_div_cancel' (Nat.minFac_dvd (k + 2 ^ k))
    have h3 := Nat.minFac_le_div (by omega) c
    generalize (k + 2 ^ k).minFac = p at *
    generalize (k + 2 ^ k) / p = q at *
    have h4 := g (q := q) h1.one_lt
    rw [h2] at h4
    have : k ≤ q := by
      by_contra! hc
      nlinarith [s k, Nat.mul_le_mul_right q h3, Nat.mul_self_lt_mul_self hc]
    have := Nat.totient_pos.2 hk
    omega
  exact ⟨(Nat.totient_eq_iff_prime hk).1 (by rw [Nat.totient_prime hp] at he; omega), hp⟩
