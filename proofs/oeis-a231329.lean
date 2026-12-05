import OMAStatements.S_oeis_a231329
import Mathlib

/-!
# OEIS A231329: if (19^n + 4^n) / 23 is an integer and prime then n is prime

Since 19 = -4 mod 23, divisibility forces n odd. For odd composite n = a * b the number
19^a + 4^a is a proper divisor of 19^n + 4^n that is a proper multiple of 23, so the
quotient by 23 factors nontrivially.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a231329.main := by
  intro n hn
  obtain ⟨hdvd, hprime⟩ := hn
  -- n is odd
  have hodd : Odd n := by
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨k, rfl⟩ := hne
    have h1 : (19 ^ (k + k) + 4 ^ (k + k)) % 23 = (2 * 16 ^ k) % 23 := by
      have e1 : (19 ^ 2) ^ k ≡ 16 ^ k [MOD 23] := Nat.ModEq.pow k (by decide)
      have e2 : (19 ^ 2) ^ k + (4 ^ 2) ^ k ≡ 16 ^ k + 16 ^ k [MOD 23] :=
        Nat.ModEq.add e1 (by norm_num; rfl)
      rw [← two_mul, pow_mul, pow_mul, two_mul (16 ^ k)]
      exact e2
    have h2 : 23 ∣ 2 * 16 ^ k := by
      rw [Nat.dvd_iff_mod_eq_zero, ← h1]
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hp : Nat.Prime 23 := by norm_num
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h | h
    · omega
    · have := hp.dvd_of_dvd_pow h
      omega
  by_contra hnp
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at hprime
  have hn2 : 2 ≤ n := by
    rcases hodd with ⟨k, rfl⟩
    omega
  obtain ⟨a, ha_dvd, ha1, han⟩ : ∃ a, a ∣ n ∧ 1 < a ∧ a < n := by
    refine ⟨n.minFac, Nat.minFac_dvd n, (Nat.minFac_prime hn1).one_lt, ?_⟩
    exact (Nat.not_prime_iff_minFac_lt hn2).1 hnp
  obtain ⟨b, rfl⟩ := ha_dvd
  have hoa : Odd a := (Nat.odd_mul.1 hodd).1
  have hob : Odd b := (Nat.odd_mul.1 hodd).2
  obtain ⟨c, hc⟩ : 23 ∣ 19 ^ a + 4 ^ a := Odd.nat_add_dvd_pow_add_pow 19 4 hoa
  obtain ⟨d, hd⟩ : 19 ^ a + 4 ^ a ∣ 19 ^ (a * b) + 4 ^ (a * b) := by
    rw [pow_mul, pow_mul]
    exact Odd.nat_add_dvd_pow_add_pow _ _ hob
  have hq : (19 ^ (a * b) + 4 ^ (a * b)) / 23 = c * d := by
    rw [hd, hc, mul_assoc]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hq] at hprime
  have h19 : 19 ^ 2 ≤ 19 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
  have h19' : 19 ^ a < 19 ^ (a * b) := Nat.pow_lt_pow_right (by norm_num) han
  have h4' : 4 ^ a ≤ 4 ^ (a * b) := Nat.pow_le_pow_right (by norm_num) han.le
  rcases (Nat.prime_mul_iff.1 hprime) with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, mul_one] at hd
    omega
  · subst h
    have h4pos : 0 < 4 ^ a := by positivity
    omega
