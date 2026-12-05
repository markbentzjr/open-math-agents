import OMAStatements.S_oeis_a371699
import Mathlib

/-!
Disproof of the conjecture a(n) <= A371641(n) in OEIS A371699, at n = 42, where the data
of the two entries give a(42) = 3562 and A371641(42) = 715.

* 715 = 5 * 11 * 13 is composite and divides the ascending concatenation
  "5" "11" "13" in base 42, which is 5 * 42^2 + 11 * 42 + 13 = 9295 = 13 * 715.
  So A371641(42) <= 715.
* No composite m <= 715 divides the descending concatenation of its prime factors in
  base 42 (checked by kernel evaluation for every m < 716), and 3562 = 2 * 13 * 137 does,
  so the set defining a(42) is nonempty and a(42) >= 716.
Primality is read off `Nat.primeFactorsList`: m > 1 is prime exactly when its list is [m].
-/

namespace OMA.A371699Disproof

open OMA.S_oeis_a371699

theorem not_prime_of {m : ℕ} (h : Nat.primeFactorsList m ≠ [m]) : ¬ m.Prime :=
  fun hp => h (Nat.primeFactorsList_prime hp)

theorem prime_of {m : ℕ} (h : Nat.primeFactorsList m = [m]) : m.Prime :=
  Nat.prime_of_mem_primeFactorsList (by rw [h]; exact List.mem_singleton_self m)

theorem lowbound (b v : ℕ)
    (h : ∀ m < v, 1 < m → (Nat.primeFactorsList m = [m] ∨
      ¬ m ∣ concat b (Nat.primeFactorsList m).reverse))
    (hne : {m : ℕ | 1 < m ∧ ¬ m.Prime ∧ m ∣ concat b m.primeFactorsList.reverse}.Nonempty) :
    v ≤ a b := by
  unfold a
  apply le_csInf hne
  rintro m ⟨h1, h2, h3⟩
  by_contra hlt
  rcases h m (by omega) h1 with h' | h'
  · exact h2 (prime_of h')
  · exact h' h3

theorem check42 : ∀ m < 716, 1 < m → (Nat.primeFactorsList m = [m] ∨
    ¬ m ∣ concat 42 (Nat.primeFactorsList m).reverse) := by
  decide +kernel

theorem a42 : 716 ≤ a 42 :=
  lowbound 42 716 check42
    ⟨3562, by norm_num, not_prime_of (by decide +kernel), by decide +kernel⟩

theorem b42 : A371641 42 ≤ 715 :=
  Nat.sInf_le ⟨by norm_num, not_prime_of (by decide +kernel), by decide +kernel⟩

end OMA.A371699Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a371699.main) := by
  intro h
  have h1 := h 42 (by norm_num)
  have h2 := OMA.A371699Disproof.a42
  have h3 := OMA.A371699Disproof.b42
  omega
