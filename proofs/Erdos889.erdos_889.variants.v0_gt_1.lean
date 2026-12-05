import FormalConjectures.ErdosProblems.«889»

-- Problem: Erdős Problem 889 — v0 gt 1
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/889.lean:61 (declaration Erdos889.erdos_889.variants.v0_gt_1)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Erdős Problem 889: `v₀ n > 1` outside eight exceptions

The statement is a theorem of Erdős and Selfridge (1967). This file gives a self-contained proof.

A prime `q` is counted by `v n k` exactly when `q ∣ n + k` and `q` divides none of
`n, …, n + k - 1`; this holds as soon as `q ∣ n + k` and `k < q`. So it suffices to find `k` such
that `n + k` has two distinct prime factors larger than `k`.

* If `n` has two distinct prime factors, take `k = 0`.
* If `n + 1` has two distinct prime factors, take `k = 1`.
* Otherwise `n` and `n + 1` are both prime powers, so one of them is a power of `2`. A short
  computation modulo `3`, `16` and `5` (in particular, the equation `2 ^ x + 1 = 3 ^ c` has no
  solution with `x ≥ 4`) shows that, outside the listed exceptions, `n + 2` is divisible by `3`
  and by another odd prime, so `k = 2` works.
-/

namespace OMA.E889

open Erdos889

lemma one_lt_v₀_of_two_primes (n k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hkp : k < p) (hkq : k < q) (hpd : p ∣ n + k) (hqd : q ∣ n + k) (hnk : n + k ≠ 0) :
    1 < v₀ n := by
  have key : ∀ r : ℕ, r.Prime → k < r → r ∣ n + k →
      r ∈ (n + k).primeFactors.filter (fun p => ∀ i ∈ Finset.range k, ¬ p ∣ n + i) :=
    fun r hr hkr hrd => Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hr, hrd, hnk⟩, fun i hi hdi => by
      have := Finset.mem_range.1 hi
      have h1 : r ∣ k - i := (Nat.dvd_add_right hdi).1 (by rwa [show n + k = n + i + (k - i) by omega] at hrd)
      have := Nat.le_of_dvd (by omega) h1
      omega⟩
  have hcard := Finset.card_le_card (Finset.insert_subset (key p hp hkp hpd)
    (Finset.singleton_subset_iff.2 (key q hq hkq hqd)))
  rw [Finset.card_pair hpq] at hcard
  exact lt_of_lt_of_le (by exact_mod_cast (hcard : 2 ≤ v n k))
    (le_iSup (fun k => ((v n k : ℕ) : ℕ∞)) k)

lemma three_pow_mod (c : ℕ) : 3 ^ c % 80 = 1 ∨ 3 ^ c % 80 = 3 ∨ 3 ^ c % 80 = 9 ∨ 3 ^ c % 80 = 27 := by
  induction c with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

lemma two_pow_mod_three (a : ℕ) :
    (a % 2 = 0 ∧ 2 ^ a % 3 = 1) ∨ (a % 2 = 1 ∧ 2 ^ a % 3 = 2) := by
  induction a with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

lemma two_pow_mod_sixteen {x : ℕ} (hx : 4 ≤ x) : 2 ^ x % 16 = 0 :=
  Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 hx)

lemma two_pow_add_one_ne_three_pow (x c : ℕ) (hx : 4 ≤ x) : 2 ^ x + 1 ≠ 3 ^ c := by
  intro h
  have h16 := two_pow_mod_sixteen hx
  have h3 := three_pow_mod c
  have h5 : 5 ∣ 2 ^ x := Nat.dvd_of_mod_eq_zero (by omega)
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5
  omega

lemma exists_prime_ne_three (m : ℕ) (hm : m ≠ 0) (h : ∀ c : ℕ, m ≠ 3 ^ c) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 3 ∧ r ∣ m := by
  by_contra hcon
  exact h _ (Nat.eq_prime_pow_of_unique_prime_dvd hm fun {d} hd hdm =>
    by_contra fun hne => hcon ⟨d, hd, hne, hdm⟩)

theorem main (n : ℕ) (hn : n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ)) : 1 < v₀ n := by
  simp at hn
  obtain ⟨h0, h1, h2, h3, h4, h7, h8, h16⟩ := hn
  by_cases hA : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n
  · obtain ⟨p, q, hp, hq, hpq, hpd, hqd⟩ := hA
    exact one_lt_v₀_of_two_primes n 0 p q hp hq hpq hp.pos hq.pos hpd hqd h0
  by_cases hB : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n + 1 ∧ q ∣ n + 1
  · obtain ⟨p, q, hp, hq, hpq, hpd, hqd⟩ := hB
    exact one_lt_v₀_of_two_primes n 1 p q hp hq hpq hp.one_lt hq.one_lt hpd hqd (by omega)
  suffices h : 3 ∣ n + 2 ∧ ∃ r : ℕ, r.Prime ∧ r ≠ 3 ∧ r ≠ 2 ∧ r ∣ n + 2 by
    obtain ⟨h3d, r, hr, hr3, hr2, hrd⟩ := h
    exact one_lt_v₀_of_two_primes n 2 3 r Nat.prime_three hr (Ne.symm hr3) (by norm_num)
      (lt_of_le_of_ne hr.two_le (Ne.symm hr2)) h3d hrd (by omega)
  have uA : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → p = q := fun p q hp hq hpd hqd =>
    by_contra fun hne => hA ⟨p, q, hp, hq, hne, hpd, hqd⟩
  have uB : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n + 1 → q ∣ n + 1 → p = q :=
    fun p q hp hq hpd hqd => by_contra fun hne => hB ⟨p, q, hp, hq, hne, hpd, hqd⟩
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨a, ha⟩ : ∃ a, n = 2 ^ a :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd h0
        (fun {d} hd hdn => uA d 2 hd Nat.prime_two hdn hev.two_dvd)⟩
    have ha5 : 5 ≤ a := by
      by_contra! hlt
      interval_cases a <;> omega
    rcases two_pow_mod_three a with ⟨hpar, hmod⟩ | ⟨hpar, hmod⟩
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have e : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
      have hb := two_pow_mod_three b
      refine ⟨Nat.dvd_of_mod_eq_zero (by omega), ?_⟩
      obtain ⟨r, hr, hr3, hrd⟩ := exists_prime_ne_three (2 ^ b + 1) (by omega)
        (fun c => two_pow_add_one_ne_three_pow b c (by omega))
      refine ⟨r, hr, hr3, ?_, hrd.trans ⟨2, by omega⟩⟩
      rintro rfl
      have : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
      omega
    · exfalso
      have h3n : 3 ∣ n + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow : n + 1 = 3 ^ (n + 1).primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
          (fun {d} hd hdn => uB d 3 hd Nat.prime_three hdn h3n)
      exact two_pow_add_one_ne_three_pow a (n + 1).primeFactorsList.length (by omega) (by omega)
  · obtain ⟨t, ht⟩ := hodd
    obtain ⟨a, ha⟩ : ∃ a, n + 1 = 2 ^ a :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
        (fun {d} hd hdn => uB d 2 hd Nat.prime_two hdn ⟨t + 1, by omega⟩)⟩
    have ha4 : 4 ≤ a := by
      by_contra! hlt
      interval_cases a <;> omega
    have h16' := two_pow_mod_sixteen ha4
    rcases two_pow_mod_three a with ⟨hpar, hmod⟩ | ⟨hpar, hmod⟩
    · exfalso
      have h3n : 3 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow : n = 3 ^ n.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd h0
          (fun {d} hd hdn => uA d 3 hd Nat.prime_three hdn h3n)
      have h3c := three_pow_mod n.primeFactorsList.length
      omega
    · refine ⟨Nat.dvd_of_mod_eq_zero (by omega), ?_⟩
      obtain ⟨r, hr, hr3, hrd⟩ := exists_prime_ne_three (n + 2) (by omega)
        (fun c hc => two_pow_add_one_ne_three_pow a c ha4 (by omega))
      refine ⟨r, hr, hr3, ?_, hrd⟩
      rintro rfl
      omega

end OMA.E889

theorem OMA.solution : type_of% @Erdos889.erdos_889.variants.v0_gt_1 :=
  OMA.E889.main
