import OMAStatements.S_oeis_a336095

namespace OMA.S_oeis_a336095

private lemma sq_le_two_pow (n : ℕ) (hn : 7 ≤ n) : n ^ 2 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
        nlinarith [Nat.mul_le_mul_left n (show 3 ≤ n by omega)]
      _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1 - 1) := by
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']

-- Bound the n-th prime by counting primes strictly below n squared.
private lemma prime_lt_sq (n : ℕ) (hn : 3 ≤ n) : prime n < n ^ 2 := by
  unfold prime
  apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp
  change n - 1 < Nat.primeCounting' (n ^ 2)
  by_cases hsmall : n < 7
  · interval_cases n <;> decide
  · let x := n ^ 2 - 1
    have hn7 : 7 ≤ n := by omega
    have hsq : 3 ≤ n ^ 2 := by nlinarith
    have hx : x + 1 = n ^ 2 := by dsimp [x]; omega
    have hxpos : x ≠ 0 := by omega
    have hbound : x + 1 ≤ 2 ^ (n - 1) := by rw [hx]; exact sq_le_two_pow n hn7
    rw [← hx, ← Nat.primeCounting_eq_primeCounting'_succ]
    by_contra! hcount
    have hlcm : Nat.lcmUpto x ≤ x ^ Nat.primeCounting x := by
      rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
      calc
        (∏ p ∈ Nat.primesLE x, p ^ p.log x) ≤ ∏ _p ∈ Nat.primesLE x, x :=
          Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hxpos
        _ = x ^ (Nat.primesLE x).card := by simp
    have hexp : (n - 1) * n < x := by
      have hmul : (n - 1) * n + n = n * n := by
        calc
          (n - 1) * n + n = ((n - 1) + 1) * n := by simp [Nat.add_mul]
          _ = n * n := by congr 1; omega
      rw [pow_two] at hx
      omega
    have hcontr : 2 ^ x < 2 ^ x := calc
      2 ^ x ≤ (x + 1) * Nat.lcmUpto x := Chebyshev.two_pow_le_mul_lcmUpto x
      _ ≤ (x + 1) * x ^ (n - 1) := by
        exact Nat.mul_le_mul_left _ (hlcm.trans (Nat.pow_le_pow_right (by omega) hcount))
      _ ≤ 2 ^ (n - 1) * (2 ^ (n - 1)) ^ (n - 1) := by
        gcongr
        omega
      _ = 2 ^ ((n - 1) * n) := by
        rw [← pow_succ', ← pow_mul, show n - 1 + 1 = n by omega]
      _ < 2 ^ x := Nat.pow_lt_pow_right (by decide) hexp
    exact lt_irrefl _ hcontr

private lemma f_pos (n : ℕ) : 0 < f n := by
  exact Nat.sqrt_pos.mpr (Nat.prime_nth_prime (n - 1)).pos

private lemma f_lt {n : ℕ} (hn : 3 ≤ n) : f n < n :=
  Nat.sqrt_lt'.mpr (prime_lt_sq n hn)

private lemma a_initial {n : ℕ} (hn : 1 ≤ n) (h₂ : n ≤ 2) : a n = 1 := by
  rw [a.eq_def]
  simp [show n ≠ 0 by omega, h₂]

private lemma a_rec {n : ℕ} (hn : 3 ≤ n) : a n = a (f n) + a (n - f n) := by
  nth_rw 1 [a.eq_def]
  simp [show n ≠ 0 by omega, show ¬ n ≤ 2 by omega, f_pos n, f_lt hn]

private lemma a_three : a 3 = 2 := by
  have hp := f_pos 3
  have hlt := f_lt (n := 3) (by decide)
  rw [a_rec (by decide), a_initial (by omega) (by omega), a_initial (by omega) (by omega)]

-- A skipped square-root value would place a prime between consecutive primes.
private lemma f_step (hL : legendre) {n : ℕ} (hn : 1 ≤ n) :
    f (n + 1) = f n ∨ f (n + 1) = f n + 1 := by
  have hindex : (n + 1) - 1 = (n - 1) + 1 := by omega
  have hmono : f n ≤ f (n + 1) := by
    apply Nat.sqrt_le_sqrt
    exact (Nat.nth_monotone Nat.infinite_setOfPred_prime) (by omega)
  suffices f (n + 1) ≤ f n + 1 by omega
  by_contra! hskip
  obtain ⟨p, hp, hlo, hhi⟩ := hL (f n + 1) (by omega)
  have hleft : prime n < p :=
    (Nat.lt_succ_sqrt' (prime n)).trans hlo
  have hright : p < prime (n + 1) := by
    apply hhi.trans_le
    exact Nat.le_sqrt'.mp (show f n + 1 + 1 ≤ f (n + 1) by omega)
  unfold prime at hleft hright
  rw [hindex] at hright
  exact (not_le_of_gt hleft) (Nat.le_nth_of_lt_nth_succ hright hp)

private lemma a_step (hL : legendre) (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ a (n + 1) ∧ a (n + 1) ≤ a n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 3
    · interval_cases n
      · rw [a_initial (by decide) (by decide), a_initial (by decide) (by decide)]
        decide
      · rw [a_initial (by decide) (by decide), a_three]
        decide
    · have hp := f_pos n
      have hlt := f_lt (n := n) (by omega)
      rw [a_rec (n := n) (by omega), a_rec (n := n + 1) (by omega)]
      rcases f_step hL hn with heq | hsucc
      · rw [heq, show n + 1 - f n = (n - f n) + 1 by omega]
        have h := ih (n - f n) (by omega) (by omega)
        omega
      · rw [hsucc, show n + 1 - (f n + 1) = n - f n by omega]
        have h := ih (f n) hlt hp
        omega

-- Each initial term is at least half its index. The recurrence preserves this bound.
private lemma index_le_two_mul_a (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2
    · rw [a_initial hn hsmall]
      omega
    · have hp := f_pos n
      have hlt := f_lt (n := n) (by omega)
      have h₁ := ih (f n) hlt hp
      have h₂ := ih (n - f n) (by omega) (by omega)
      rw [a_rec (by omega)]
      omega

end OMA.S_oeis_a336095

open OMA.S_oeis_a336095 in
theorem OMA.solution : type_of% @OMA.S_oeis_a336095.main := by
  intro hL m hm
  have hitBelow (n : ℕ) (hn : 1 ≤ n) (h : m ≤ a n) :
      ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases heq : a n = m
      · exact ⟨n, hn, heq⟩
      · have hn₂ : 2 ≤ n := by
          by_contra! hsmall
          have ha := a_initial hn (by omega)
          omega
        have hs := (a_step hL (n - 1) (by omega)).2
        rw [show n - 1 + 1 = n by omega] at hs
        exact ih (n - 1) (by omega) (by omega) (by omega)
  have hbound := index_le_two_mul_a (2 * m) (by omega)
  exact hitBelow (2 * m) (by omega) (by omega)
