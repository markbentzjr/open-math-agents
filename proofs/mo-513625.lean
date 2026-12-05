import OMAStatements.S_mo_513625
import Mathlib

/-!
# MathOverflow 513625: `3n ∓ 2` are twin-type primes exactly when `n` avoids four forms

For odd `n ≥ 3`, both `3n - 2` and `3n + 2` are prime iff `n` is not of the form
`12xy ∓ 2x ∓ 2y ± 1` (four sign patterns, `x, y ≥ 1`).

The four forms are exactly the factorizations:

* `n = 12xy - 2x - 2y + 1`  ⟺  `3n - 2 = (6x - 1)(6y - 1)`,
* `n = 12xy + 2x + 2y + 1`  ⟺  `3n - 2 = (6x + 1)(6y + 1)`,
* `n = 12xy + 2x - 2y - 1`  ⟺  `3n + 2 = (6x - 1)(6y + 1)`,
* `n = 12xy - 2x + 2y - 1`  ⟺  `3n + 2 = (6x + 1)(6y - 1)`.

1. If `n` has one of the forms, then `3n - 2` or `3n + 2` is a product of two integers `≥ 5`, so
   it is not prime.
2. Conversely, suppose `m = 3n ∓ 2` is composite, `m = a · b` with `1 < a, b`. Since `n` is odd,
   `m` is odd and not divisible by `3`, so `a, b ≡ ±1 (mod 6)` and `a, b ≥ 5`. Moreover
   `3n - 2 ≡ 1` and `3n + 2 ≡ 5 (mod 6)`, so the signs of `a, b` agree for `3n - 2` and differ for
   `3n + 2`. Writing `a = 6x ± 1`, `b = 6y ± 1` with `x, y ≥ 1` gives one of the four forms.
-/

namespace OMA.S_mo_513625

/-- Step 1: a natural number equal to a product of two integers `≥ 2` is not prime. -/
lemma not_prime_of_mul {m : ℕ} {u v : ℤ} (hu : 2 ≤ u) (hv : 2 ≤ v) (h : (m : ℤ) = u * v) :
    ¬ m.Prime := by
  intro hp
  have hdvd : (u.toNat) ∣ m := by
    refine ⟨v.toNat, ?_⟩
    have : ((u.toNat * v.toNat : ℕ) : ℤ) = u * v := by
      push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact_mod_cast h.trans this.symm
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · omega
  · -- u = m forces v = 1, contradicting v ≥ 2
    have hu' : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
    rw [h1] at hu'
    rw [← hu'] at h
    have hm : (0 : ℤ) < m := by exact_mod_cast hp.pos
    nlinarith

/-- Step 2: a composite number `m ≥ 2` coprime to `6` splits as `a · b` with `a, b ≥ 5`,
both `≡ ±1 (mod 6)`. -/
lemma split {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    ∃ a b : ℕ, m = a * b ∧ 5 ≤ a ∧ 5 ≤ b ∧ (a % 6 = 1 ∨ a % 6 = 5) ∧ (b % 6 = 1 ∨ b % 6 = 5) := by
  -- take a to be the least prime factor of m; it is a proper factor since m is not prime
  have hm1 : m ≠ 1 := by omega
  obtain ⟨a, ha, ha1, ham⟩ : ∃ a, a ∣ m ∧ 2 ≤ a ∧ a < m :=
    ⟨m.minFac, Nat.minFac_dvd m, (Nat.minFac_prime hm1).two_le,
      (Nat.not_prime_iff_minFac_lt hm).mp hnp⟩
  obtain ⟨b, rfl⟩ := ha
  have hb : 2 ≤ b := by
    rcases Nat.lt_or_ge b 2 with h | h
    · interval_cases b <;> omega
    · exact h
  -- neither factor is divisible by 2 or 3
  have a2 : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exfalso; have : 2 ∣ a * b := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) b; omega
    · exact h
  have b2 : b % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · exfalso; have : 2 ∣ a * b := Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) a; omega
    · exact h
  have a3 : a % 3 ≠ 0 := fun h => h3 (Nat.mod_eq_zero_of_dvd
    (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) b))
  have b3 : b % 3 ≠ 0 := fun h => h3 (Nat.mod_eq_zero_of_dvd
    (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) a))
  exact ⟨a, b, rfl, by omega, by omega, by omega, by omega⟩

end OMA.S_mo_513625

open OMA.S_mo_513625 in
theorem OMA.solution : type_of% @OMA.S_mo_513625.main := by
  intro n hodd hn
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  constructor
  · -- Step 1: a form makes 3n - 2 or 3n + 2 a product of two integers ≥ 5
    rintro ⟨hp1, hp2⟩ ⟨x, y, hx, hy, h | h | h | h⟩
    · exact not_prime_of_mul (m := 3 * n - 2) (u := 6 * x - 1) (v := 6 * y - 1) (by omega)
        (by omega) (by push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * n)]; rw [h]; ring) hp1
    · exact not_prime_of_mul (m := 3 * n - 2) (u := 6 * x + 1) (v := 6 * y + 1) (by omega)
        (by omega) (by push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * n)]; rw [h]; ring) hp1
    · exact not_prime_of_mul (m := 3 * n + 2) (u := 6 * x - 1) (v := 6 * y + 1) (by omega)
        (by omega) (by push_cast; rw [h]; ring) hp2
    · exact not_prime_of_mul (m := 3 * n + 2) (u := 6 * x + 1) (v := 6 * y - 1) (by omega)
        (by omega) (by push_cast; rw [h]; ring) hp2
  · -- Step 2: if one of them is composite, read off the form from its factorization
    intro hform
    by_contra hcon
    apply hform
    rcases not_and_or.mp hcon with h1 | h2
    · obtain ⟨a, b, hab, ha, hb, ha6, hb6⟩ :=
        split (m := 3 * n - 2) (by omega) h1 (by omega) (by omega)
      -- 3n - 2 ≡ 1 (mod 6), so a and b have the same residue
      have hm6 : (3 * n - 2) % 6 = 1 := by omega
      rcases ha6 with ha6 | ha6 <;> rcases hb6 with hb6 | hb6
      · refine ⟨(a / 6 : ℕ), (b / 6 : ℕ), by omega, by omega, Or.inr (Or.inl ?_)⟩
        have e : ((3 * n - 2 : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by rw [hab]
        push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * n)] at e
        have ea : (a : ℤ) = 6 * ((a / 6 : ℕ) : ℤ) + 1 := by omega
        have eb : (b : ℤ) = 6 * ((b / 6 : ℕ) : ℤ) + 1 := by omega
        rw [ea, eb] at e
        -- cancel the factor 3 from 3n = 3 · (form)
        refine Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by norm_num) ?_
        linear_combination e
      · exfalso; rw [hab, Nat.mul_mod, ha6, hb6] at hm6; norm_num at hm6
      · exfalso; rw [hab, Nat.mul_mod, ha6, hb6] at hm6; norm_num at hm6
      · refine ⟨((a + 1) / 6 : ℕ), ((b + 1) / 6 : ℕ), by omega, by omega, Or.inl ?_⟩
        have e : ((3 * n - 2 : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by rw [hab]
        push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * n)] at e
        have ea : (a : ℤ) = 6 * (((a + 1) / 6 : ℕ) : ℤ) - 1 := by omega
        have eb : (b : ℤ) = 6 * (((b + 1) / 6 : ℕ) : ℤ) - 1 := by omega
        rw [ea, eb] at e
        -- cancel the factor 3 from 3n = 3 · (form)
        refine Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by norm_num) ?_
        linear_combination e
    · obtain ⟨a, b, hab, ha, hb, ha6, hb6⟩ :=
        split (m := 3 * n + 2) (by omega) h2 (by omega) (by omega)
      -- 3n + 2 ≡ 5 (mod 6), so a and b have opposite residues
      have hm6 : (3 * n + 2) % 6 = 5 := by omega
      rcases ha6 with ha6 | ha6 <;> rcases hb6 with hb6 | hb6
      · exfalso; rw [hab, Nat.mul_mod, ha6, hb6] at hm6; norm_num at hm6
      · refine ⟨(a / 6 : ℕ), ((b + 1) / 6 : ℕ), by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have e : ((3 * n + 2 : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by rw [hab]
        push_cast at e
        have ea : (a : ℤ) = 6 * ((a / 6 : ℕ) : ℤ) + 1 := by omega
        have eb : (b : ℤ) = 6 * (((b + 1) / 6 : ℕ) : ℤ) - 1 := by omega
        rw [ea, eb] at e
        -- cancel the factor 3 from 3n = 3 · (form)
        refine Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by norm_num) ?_
        linear_combination e
      · refine ⟨((a + 1) / 6 : ℕ), (b / 6 : ℕ), by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        have e : ((3 * n + 2 : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by rw [hab]
        push_cast at e
        have ea : (a : ℤ) = 6 * (((a + 1) / 6 : ℕ) : ℤ) - 1 := by omega
        have eb : (b : ℤ) = 6 * ((b / 6 : ℕ) : ℤ) + 1 := by omega
        rw [ea, eb] at e
        -- cancel the factor 3 from 3n = 3 · (form)
        refine Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by norm_num) ?_
        linear_combination e
      · exfalso; rw [hab, Nat.mul_mod, ha6, hb6] at hm6; norm_num at hm6
