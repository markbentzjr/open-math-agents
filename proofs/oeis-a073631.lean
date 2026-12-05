import OMAStatements.S_oeis_a073631
import Mathlib

-- Problem oeis-a073631: https://oeis.org/A073631
-- The statement is refuted by the counterexample
--   k = 3842760169 ^ 2 = 14766805716452908561.
-- The number p = 3842760169 satisfies p ^ 2 ∣ 3 ^ (p - 1) - 2 ^ (p - 1) (it is the second term of
-- OEIS A376896, the Wieferich primes to base 3/2), hence k = p ^ 2 divides 3 ^ (k - 1) - 2 ^ (k - 1).
-- So k is a term of A073631 which is a perfect square other than 1 and 529 (and a nonsquarefree
-- term not divisible by 23 ^ 2).  Only the first conjunct of the statement is needed below.
--
-- The divisibility is checked inside the kernel by modular exponentiation with repeated squaring
-- (`pm`, 64 squarings, since k - 1 < 2 ^ 64): both 3 ^ (k - 1) and 2 ^ (k - 1) leave the same
-- remainder modulo k.  Primality of p is not needed: k = p * p is visibly not prime.

namespace B1Wief

/-- Modular exponentiation by repeated squaring, with a fuel argument:
`pm m f b e = b ^ e % m` as soon as `e < 2 ^ f`. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
      if e = 0 then 1 % m
      else if e % 2 = 1 then (b * pm m f (b * b % m) (e / 2)) % m
      else pm m f (b * b % m) (e / 2)

theorem pm_eq (m : ℕ) : ∀ f b e : ℕ, e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [pm]
  | succ f ih =>
    intro b e he
    by_cases h0 : e = 0
    · subst h0
      simp [pm]
    · have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
      by_cases h1 : e % 2 = 1
      · have he2 : 2 * (e / 2) + 1 = e := by omega
        have step : pm m (f + 1) b e = (b * pm m f (b * b % m) (e / 2)) % m := by
          rw [pm, if_neg h0, if_pos h1]
        rw [step, ih _ _ hlt, key, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', he2]
      · have he2 : 2 * (e / 2) = e := by omega
        have step : pm m (f + 1) b e = pm m f (b * b % m) (e / 2) := by
          rw [pm, if_neg h0, if_neg h1]
        rw [step, ih _ _ hlt, key, he2]

theorem dvd_of_pm (k : ℕ) (hk : k - 1 < 2 ^ 64)
    (h : pm k 64 3 (k - 1) = pm k 64 2 (k - 1)) : k ∣ 3 ^ (k - 1) - 2 ^ (k - 1) := by
  rw [pm_eq _ _ _ _ hk, pm_eq _ _ _ _ hk] at h
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)

/-- Both powers leave the remainder 11306758498597606798. -/
theorem pm_value :
    pm 14766805716452908561 64 3 (14766805716452908561 - 1) =
      pm 14766805716452908561 64 2 (14766805716452908561 - 1) := by
  decide +kernel

theorem big_dvd : (14766805716452908561 : ℕ) ∣
    3 ^ (14766805716452908561 - 1) - 2 ^ (14766805716452908561 - 1) :=
  dvd_of_pm 14766805716452908561 (by norm_num) pm_value

theorem not_prime_big : ¬ Nat.Prime 14766805716452908561 :=
  Nat.not_prime_of_mul_eq (show 3842760169 * 3842760169 = 14766805716452908561 by norm_num)
    (by norm_num) (by norm_num)

end B1Wief

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073631.main) := by
  intro h
  have hmem : (14766805716452908561 : ℕ) ∈ OMA.S_oeis_a073631.a073631Set := by
    show 0 < 14766805716452908561 ∧ ¬ Nat.Prime 14766805716452908561 ∧
      14766805716452908561 ∣ 3 ^ (14766805716452908561 - 1) - 2 ^ (14766805716452908561 - 1)
    exact ⟨by norm_num, B1Wief.not_prime_big, B1Wief.big_dvd⟩
  have hsq : IsSquare (14766805716452908561 : ℕ) := ⟨3842760169, by norm_num⟩
  rcases h.1 _ hmem hsq with h1 | h1
  · norm_num at h1
  · norm_num at h1
