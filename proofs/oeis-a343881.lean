import OMAStatements.S_oeis_a343881
import Mathlib

/-!
Disproof of the conjecture T(p,k) = A064549(k) for fixed k > 1 and large primes p, at k = 12.

A064549(12) = 12 * 2 * 3 = 72. If 12^x * 72^y = c^p, then comparing the exponents of 2 and 3
gives p | 2x + 3y and p | x + 2y, hence p | 2(x + 2y) - (2x + 3y) = y, impossible for
0 < y < p. So 72 is never a candidate in row p, and T(p,12) is not 72 for any prime p
(in fact T(p,12) = 144 for every prime p >= 13).
-/

namespace OMA.A343881Disproof

open OMA.S_oeis_a343881

theorem not_good (p : ℕ) : ¬ IsGood p 12 72 := by
  rintro ⟨c, x, y, hc, hx, hy, hxp, hyp, h⟩
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_three
  have e : (12 : ℕ) ^ x * 72 ^ y = 2 ^ (2 * x + 3 * y) * 3 ^ (x + 2 * y) := by
    have h12 : (12 : ℕ) ^ x = 2 ^ (2 * x) * 3 ^ x := by rw [pow_mul, ← mul_pow]; norm_num
    have h72 : (72 : ℕ) ^ y = 2 ^ (3 * y) * 3 ^ (2 * y) := by
      rw [pow_mul, pow_mul, ← mul_pow]; norm_num
    rw [h12, h72, pow_add, pow_add]
    ring
  rw [e] at h
  have h23 : ¬ 2 ∣ 3 ^ (x + 2 * y) := fun hd => by
    have := Nat.prime_two.dvd_of_dvd_pow hd
    omega
  have h32 : ¬ 3 ∣ 2 ^ (2 * x + 3 * y) := fun hd => by
    have := Nat.prime_three.dvd_of_dvd_pow hd
    omega
  have v2 : padicValNat 2 (2 ^ (2 * x + 3 * y) * 3 ^ (x + 2 * y)) = 2 * x + 3 * y := by
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h23]
    simp
  have v3 : padicValNat 3 (2 ^ (2 * x + 3 * y) * 3 ^ (x + 2 * y)) = x + 2 * y := by
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h32]
    simp
  rw [h, padicValNat.pow c p] at v2 v3
  have d2 : p ∣ 2 * x + 3 * y := ⟨_, v2.symm⟩
  have d3 : p ∣ 2 * (x + 2 * y) := Dvd.dvd.mul_left ⟨_, v3.symm⟩ 2
  have dy : p ∣ 2 * (x + 2 * y) - (2 * x + 3 * y) := Nat.dvd_sub d3 d2
  rw [show 2 * (x + 2 * y) - (2 * x + 3 * y) = y by omega] at dy
  have := Nat.le_of_dvd hy dy
  omega

theorem a12 : a064549 12 = 72 := by decide +kernel

end OMA.A343881Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a343881.main) := by
  intro h
  obtain ⟨P, hP⟩ := h 12 (by norm_num)
  obtain ⟨p, hPp, hp⟩ := Nat.exists_infinite_primes P
  have hT := hP p hp hPp
  rw [OMA.A343881Disproof.a12] at hT
  unfold OMA.S_oeis_a343881.T at hT
  by_cases hne : ({m : ℕ | 12 < m ∧ OMA.S_oeis_a343881.IsGood p 12 m} : Set ℕ).Nonempty
  · have hm := Nat.sInf_mem hne
    rw [hT] at hm
    exact OMA.A343881Disproof.not_good p hm.2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty] at hT
    omega
