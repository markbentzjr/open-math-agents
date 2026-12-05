import OMAReductions.R_oeis_a005278_R1
import Mathlib

-- Step oeis-a005278.R1.H1: for odd composite 1 < k ≤ 10000, k + 1 is a sum of two distinct primes.
-- A finite Goldbach verification: every even N with 8 ≤ N ≤ 10000 is p + q with primes p < q.
-- Source: OEIS A005278 (https://oeis.org/A005278) and the reduction oeis-a005278.R1; the witnesses
-- (least prime p with N - p prime, always p ≤ 173) are recomputed and checked in the Lean kernel
-- by trial division, which is a complete primality test below 101 ^ 2 = 10201.

namespace OMA.A005278R1H1

/-- Trial division by 2, …, 100: a complete primality test for numbers below 10201. -/
def isP (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 99).all (fun i => decide (p % (i + 2) ≠ 0) || decide (p ≤ i + 2))

theorem isP_sound {p : ℕ} (h : isP p = true) (hp : p < 10201) : p.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hlt : p.minFac < p := (Nat.not_prime_iff_minFac_lt h2).mp hnp
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hd2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hd100 : p.minFac ≤ 100 := by
    by_contra hc
    have h101 : 101 ≤ p.minFac := by omega
    have hpow : 101 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left h101 2
    norm_num at hpow
    omega
  have hmem := hall (p.minFac - 2) (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
  have e : p.minFac - 2 + 2 = p.minFac := by omega
  rw [e] at hmem
  rcases hmem with h1 | h1
  · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · omega

/-- The least Goldbach primes that occur for even numbers up to 10000. -/
def cand : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 103,
    127, 139, 157, 173]

theorem cand_prime : cand.all isP = true := by decide +kernel

/-- `N` is a sum of a candidate prime `p` and a larger prime. -/
def ok (N : ℕ) : Bool := cand.any (fun p => decide (2 * p < N) && isP (N - p))

/-- The even numbers `2 * (a + i) + 8` with `i < n` all pass the check. -/
def allOkFrom (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => ok (2 * (a + n) + 8) && allOkFrom a n

theorem allOkFrom_spec (a : ℕ) :
    ∀ n : ℕ, allOkFrom a n = true → ∀ i : ℕ, i < n → ok (2 * (a + i) + 8) = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [allOkFrom, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

theorem all5000 : allOkFrom 0 5000 = true := by decide +kernel

theorem ok_of_lt (i : ℕ) (hi : i < 5000) : ok (2 * i + 8) = true := by
  rw [← zero_add i]
  exact allOkFrom_spec 0 5000 all5000 i hi

theorem goldbach_small (N : ℕ) (hN : ok N = true) (hle : N ≤ 10000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = N := by
  unfold ok at hN
  rw [List.any_eq_true] at hN
  obtain ⟨p, hpmem, hp⟩ := hN
  rw [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hlt, hq⟩ := hp
  have hpP : isP p = true := (List.all_eq_true.mp cand_prime) p hpmem
  exact ⟨p, N - p, isP_sound hpP (by omega), isP_sound hq (by omega), by omega, by omega⟩

end OMA.A005278R1H1

theorem OMA.solution : OMA.R_oeis_a005278_R1.H1 := by
  intro k hodd h1 hnp hle
  obtain ⟨m, rfl⟩ := hodd
  have hm : 4 ≤ m := by
    by_contra hc
    have hm3 : m ≤ 3 := by omega
    interval_cases m
    · omega
    · exact hnp (by norm_num)
    · exact hnp (by norm_num)
    · exact hnp (by norm_num)
  have hok := OMA.A005278R1H1.ok_of_lt (m - 3) (by omega)
  have e : 2 * (m - 3) + 8 = 2 * m + 1 + 1 := by omega
  rw [e] at hok
  exact OMA.A005278R1H1.goldbach_small (2 * m + 1 + 1) hok (by omega)
