import OMAReductions.R_oeis_a395522_R1

/-!
# Proof of oeis-a395522.R1.H2: Rank and sign lower bound on late iterated Fibonacci periods

For any `k = c 0 > 1` whose Pisano chain `c` reaches `c s = 24 * 5 ^ a`, we prove that every
positive period `d` of `iterFib m · % c 0` (for `m ≥ s + 4`) is divisible by `12 * 5 ^ a`.

1. Define the Fibonacci rank of apparition `rank n` (`n ∣ Nat.fib x ↔ rank n ∣ x`) and prove
   `rank n ∣ pi(n) ∣ 4 * rank n`, `rank (2 ^ k) ∣ 3 * 2 ^ k`, `rank (3 ^ k) ∣ 4 * 3 ^ k`,
   and `rank (5 ^ a) = 5 ^ a`.
2. Deduce that `iterRank s (c 0)` has the same coprime-to-6 divisors as `c s = 24 * 5 ^ a`,
   so `5 ^ a ∣ iterRank m (c 0) ∣ d` for all `m ≥ s`.
3. If `2 ∣ iterRank s (c 0)` or `3 ∣ iterRank s (c 0)`, then `12 ∣ iterRank m (c 0) ∣ d` for `m ≥ s + 4`.
4. Otherwise `iterRank s (c 0) = 5 ^ a` with `a ≥ 1`, `c 0 ≥ 3`, and every `iterRank j (c 0)` is odd.
   Then `6 * 5 ^ a` is refuted at `x = 1`, and `8 * 5 ^ a` is refuted at `x = 2` (even `a`) or `x = 4` (odd `a`),
   since all three orbits land in `{1, 13, 17} (mod 24)` and `-1 (mod 5 ^ a)`, which descends to `-1 (mod c 0)`.
-/

namespace IterFibPeriodBound

open OMA.S_oeis_a395522 OMA.R_oeis_a395522_R1

-- ============================================================================
-- Section 1: Elementary Fibonacci identities (addition, Cassini, 2/3/5-tupling)
-- ============================================================================

private lemma fib_add_succ (a b : ℕ) :
    Nat.fib (a + b + 1) = Nat.fib a * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    match b with
    | 0 => simp
    | 1 =>
      simp only [Nat.fib_one, mul_one]
      rw [show a + 1 + 1 = a + 2 by omega, Nat.fib_add_two]
      ring
    | b + 2 =>
      have h0 := ih b (by omega) a
      have h1 := ih (b + 1) (by omega) a
      rw [show a + (b + 2) + 1 = (a + b + 1) + 2 by omega, Nat.fib_add_two]
      rw [show a + b + 1 + 1 = a + (b + 1) + 1 by omega, h1, h0]
      have hb1 : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
      have hb2 : Nat.fib (b + 3) = Nat.fib (b + 1) + Nat.fib (b + 2) := Nat.fib_add_two
      rw [show b + 2 + 1 = b + 3 by omega, hb2, hb1]
      ring

private lemma fib_cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n))
    have h3 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n + 1))
    rw [show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega, h3, h2, pow_succ]
    rw [h2] at ih
    linear_combination -ih

private lemma fib_two_mul_int (m : ℕ) :
    (Nat.fib (2 * m) : ℤ) = (Nat.fib m : ℤ) * (2 * (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ)) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := fib_add_succ m (m + 1)
    rw [show m + (m + 1) + 1 = 2 * (m + 1) by omega, show m + 1 + 1 = m + 2 by omega] at h
    have h2 : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m))
    have h' : (Nat.fib (2 * (m + 1)) : ℤ) =
        (Nat.fib m : ℤ) * (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast h
    rw [show m + 1 + 1 = m + 2 by omega]
    nlinarith [h', h2]

private lemma fib_two_mul_succ_int (m : ℕ) :
    (Nat.fib (2 * m + 1) : ℤ) = (Nat.fib m : ℤ) ^ 2 + (Nat.fib (m + 1) : ℤ) ^ 2 := by
  have h := fib_add_succ m m
  rw [show m + m + 1 = 2 * m + 1 by omega] at h
  have h' : (Nat.fib (2 * m + 1) : ℤ) =
      (Nat.fib m : ℤ) * (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
    exact_mod_cast h
  linarith [h']

private lemma fib_three_mul_int (m : ℕ) :
    (Nat.fib (3 * m) : ℤ) = (Nat.fib m : ℤ) * (5 * (Nat.fib m : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ m) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := fib_add_succ (2 * (m + 1) - 1) (m + 1)
    rw [show 2 * (m + 1) - 1 + (m + 1) + 1 = 3 * (m + 1) by omega,
        show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega] at h
    have h2m := fib_two_mul_int (m + 1)
    have h2m1 := fib_two_mul_succ_int (m + 1)
    have hprev : (Nat.fib (2 * (m + 1) - 1) : ℤ) = (Nat.fib (2 * (m + 1) + 1) : ℤ) - (Nat.fib (2 * (m + 1)) : ℤ) := by
      have : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * (m + 1) - 1) + Nat.fib (2 * (m + 1)) := by
        rw [show 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 by omega, Nat.fib_add_two,
            show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]
      omega
    have hcas := fib_cassini (m + 1)
    have h2 : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m + 1))
    have h' : (Nat.fib (3 * (m + 1)) : ℤ) =
        (Nat.fib (2 * (m + 1) - 1) : ℤ) * (Nat.fib (m + 1) : ℤ) +
        (Nat.fib (2 * (m + 1)) : ℤ) * (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast h
    have hsq : (Nat.fib (m + 2) : ℤ) ^ 2 - (Nat.fib (m + 2) : ℤ) * (Nat.fib (m + 1) : ℤ) -
        (Nat.fib (m + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (m + 1) := by
      rw [h2] at hcas; linarith
    calc (Nat.fib (3 * (m + 1)) : ℤ)
        = ((Nat.fib (m + 1) : ℤ) ^ 2 + (Nat.fib (m + 2) : ℤ) ^ 2 -
            (Nat.fib (m + 1) : ℤ) * (2 * (Nat.fib (m + 2) : ℤ) - (Nat.fib (m + 1) : ℤ))) *
            (Nat.fib (m + 1) : ℤ) +
          ((Nat.fib (m + 1) : ℤ) * (2 * (Nat.fib (m + 2) : ℤ) - (Nat.fib (m + 1) : ℤ))) *
            (Nat.fib (m + 2) : ℤ) := by rw [h', hprev, h2m1, h2m]
      _ = (Nat.fib (m + 1) : ℤ) * (5 * (Nat.fib (m + 1) : ℤ) ^ 2 +
            3 * ((Nat.fib (m + 2) : ℤ) ^ 2 - (Nat.fib (m + 2) : ℤ) * (Nat.fib (m + 1) : ℤ) -
              (Nat.fib (m + 1) : ℤ) ^ 2)) := by ring
      _ = (Nat.fib (m + 1) : ℤ) * (5 * (Nat.fib (m + 1) : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ (m + 1)) := by
          rw [hsq]

private lemma fib_five_mul_int (m : ℕ) :
    (Nat.fib (5 * m) : ℤ) = (Nat.fib m : ℤ) *
      (25 * (Nat.fib m : ℤ) ^ 4 + 25 * (-1 : ℤ) ^ m * (Nat.fib m : ℤ) ^ 2 + 5) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := fib_add_succ (3 * (m + 1) - 1) (2 * (m + 1))
    rw [show 3 * (m + 1) - 1 + 2 * (m + 1) + 1 = 5 * (m + 1) by omega,
        show 3 * (m + 1) - 1 + 1 = 3 * (m + 1) by omega] at h
    have h2m := fib_two_mul_int (m + 1)
    have h2m1 := fib_two_mul_succ_int (m + 1)
    have h3m := fib_three_mul_int (m + 1)
    have h3prev : (Nat.fib (3 * (m + 1) - 1) : ℤ) =
        (Nat.fib (2 * (m + 1) - 1) : ℤ) * (Nat.fib m : ℤ) +
        (Nat.fib (2 * (m + 1)) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      have ha := fib_add_succ (2 * (m + 1) - 1) m
      rw [show 2 * (m + 1) - 1 + m + 1 = 3 * (m + 1) - 1 by omega,
          show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega] at ha
      exact_mod_cast ha
    have h2prev : (Nat.fib (2 * (m + 1) - 1) : ℤ) =
        (Nat.fib (2 * (m + 1) + 1) : ℤ) - (Nat.fib (2 * (m + 1)) : ℤ) := by
      have : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * (m + 1) - 1) + Nat.fib (2 * (m + 1)) := by
        rw [show 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 by omega, Nat.fib_add_two,
            show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]
      omega
    have hm2 : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m))
    have hcas := fib_cassini (m + 1)
    have h3 : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m + 1))
    have hsq : (Nat.fib (m + 2) : ℤ) ^ 2 - (Nat.fib (m + 2) : ℤ) * (Nat.fib (m + 1) : ℤ) -
        (Nat.fib (m + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (m + 1) := by
      rw [h3] at hcas; linarith
    have h' : (Nat.fib (5 * (m + 1)) : ℤ) =
        (Nat.fib (3 * (m + 1) - 1) : ℤ) * (Nat.fib (2 * (m + 1)) : ℤ) +
        (Nat.fib (3 * (m + 1)) : ℤ) * (Nat.fib (2 * (m + 1) + 1) : ℤ) := by
      exact_mod_cast h
    have hsign2 : ((-1 : ℤ) ^ (m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    set a : ℤ := (Nat.fib (m + 1) : ℤ)
    set b : ℤ := (Nat.fib (m + 2) : ℤ)
    set s : ℤ := (-1 : ℤ) ^ (m + 1)
    have hfm : (Nat.fib m : ℤ) = b - a := by linarith
    have hb2 : b ^ 2 = a * b + a ^ 2 + s := by linarith
    rw [h', h3prev, h2prev, h3m, h2m1, h2m, hfm]
    have hb4 : b ^ 4 = (a * b + a ^ 2 + s) ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2]
    have hb3 : b ^ 3 = b * (a * b + a ^ 2 + s) := by rw [show b ^ 3 = b * b ^ 2 by ring, hb2]
    ring_nf
    rw [hb4, hb3, hb2]
    ring_nf
    rw [hb2, hsign2]
    ring

-- ============================================================================
-- Section 2: Modular shift lemmas for Fibonacci
-- ============================================================================

private lemma fib_add_mul_zmod {n r : ℕ} (hr : n ∣ Nat.fib r) :
    ∀ k : ℕ, (Nat.fib (k + r) : ℤ) ≡ (Nat.fib (r + 1) : ℤ) * (Nat.fib k : ℤ) [ZMOD (n : ℤ)] := by
  have hrZ : (n : ℤ) ∣ (Nat.fib r : ℤ) := Int.ofNat_dvd.mpr hr
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [zero_add, Nat.fib_zero, Nat.cast_zero, mul_zero]
      exact Int.modEq_zero_iff_dvd.mpr hrZ
    | 1 =>
      simp only [Nat.fib_one, Nat.cast_one, mul_one, add_comm 1 r]
      rfl
    | k + 2 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have hl : (Nat.fib (k + 2 + r) : ℤ) = (Nat.fib (k + r) : ℤ) + (Nat.fib (k + 1 + r) : ℤ) := by
        rw [show k + 2 + r = (k + r) + 2 by omega, show k + 1 + r = (k + r) + 1 by omega]
        exact_mod_cast (Nat.fib_add_two (n := k + r))
      have hr2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k))
      rw [hl, hr2, mul_add]
      exact h0.add h1

private lemma fib_add_j_mul_zmod {n r : ℕ} (hr : n ∣ Nat.fib r) (j : ℕ) :
    ∀ k : ℕ, (Nat.fib (k + j * r) : ℤ) ≡ (Nat.fib (r + 1) : ℤ) ^ j * (Nat.fib k : ℤ) [ZMOD (n : ℤ)] := by
  induction j with
  | zero => intro k; simp
  | succ j ih =>
    intro k
    rw [show k + (j + 1) * r = (k + j * r) + r by ring, pow_succ', mul_assoc]
    exact (fib_add_mul_zmod hr (k + j * r)).trans ((Int.ModEq.refl _).mul (ih k))

private lemma fib_succ_sq_zmod {n r : ℕ} (hr : n ∣ Nat.fib r) :
    (Nat.fib (r + 1) : ℤ) ^ 2 ≡ (-1 : ℤ) ^ r [ZMOD (n : ℤ)] := by
  have hcas := fib_cassini r
  have hrZ : (n : ℤ) ∣ (Nat.fib r : ℤ) := Int.ofNat_dvd.mpr hr
  rw [Int.modEq_iff_dvd]
  have : (-1 : ℤ) ^ r - (Nat.fib (r + 1) : ℤ) ^ 2 = -(Nat.fib (r + 2) : ℤ) * (Nat.fib r : ℤ) := by
    linarith
  rw [this]
  exact dvd_mul_of_dvd_right hrZ _

private lemma fib_period_four_mul {n r : ℕ} (hr : n ∣ Nat.fib r) (k : ℕ) :
    Nat.fib (k + 4 * r) % n = Nat.fib k % n := by
  have h4 := fib_add_j_mul_zmod hr 4 k
  have hsq := fib_succ_sq_zmod hr
  have hpow4 : (Nat.fib (r + 1) : ℤ) ^ 4 ≡ 1 [ZMOD (n : ℤ)] := by
    have := hsq.pow 2
    rw [← pow_mul, ← pow_mul] at this
    have hev : (-1 : ℤ) ^ (r * 2) = 1 := by
      rw [mul_comm, pow_mul]; norm_num
    simpa [hev] using this
  have hmod : (Nat.fib (k + 4 * r) : ℤ) ≡ (Nat.fib k : ℤ) [ZMOD (n : ℤ)] := by
    calc (Nat.fib (k + 4 * r) : ℤ)
        ≡ (Nat.fib (r + 1) : ℤ) ^ 4 * (Nat.fib k : ℤ) [ZMOD (n : ℤ)] := h4
      _ ≡ 1 * (Nat.fib k : ℤ) [ZMOD (n : ℤ)] := hpow4.mul_right _
      _ = (Nat.fib k : ℤ) := one_mul _
  exact Int.natCast_modEq_iff.mp hmod

private lemma fib_congr_four_mul {n r : ℕ} (hr : n ∣ Nat.fib r) {x y : ℕ}
    (hxy : x % (4 * r) = y % (4 * r)) : Nat.fib x % n = Nat.fib y % n := by
  have step : ∀ q a, Nat.fib (a + q * (4 * r)) % n = Nat.fib a % n := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      rw [show a + (q + 1) * (4 * r) = (a + q * (4 * r)) + 4 * r by ring]
      exact (fib_period_four_mul hr _).trans (ih a)
  have hx := step (x / (4 * r)) (x % (4 * r))
  have hy := step (y / (4 * r)) (y % (4 * r))
  rw [Nat.mod_add_div' x (4 * r)] at hx
  rw [Nat.mod_add_div' y (4 * r)] at hy
  rw [hx, hy, hxy]

private lemma fib_two_mul_sub_one_zmod {n r : ℕ} (hr : n ∣ Nat.fib r) (hodd : r % 2 = 1) :
    (Nat.fib (2 * r - 1) : ℤ) ≡ -1 [ZMOD (n : ℤ)] := by
  have hrpos : 1 ≤ r := by omega
  have h2r : (Nat.fib (2 * r) : ℤ) ≡ 0 [ZMOD (n : ℤ)] := by
    simpa using fib_add_j_mul_zmod hr 2 0
  have h2r1 : (Nat.fib (2 * r + 1) : ℤ) ≡ -1 [ZMOD (n : ℤ)] := by
    have h1 := fib_add_j_mul_zmod hr 2 1
    simp only [Nat.fib_one, Nat.cast_one, mul_one, add_comm 1 (2 * r)] at h1
    have hsq := fib_succ_sq_zmod hr
    have hneg : (-1 : ℤ) ^ r = -1 := by
      obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
      rw [pow_succ, pow_mul]; norm_num
    rw [hneg] at hsq
    exact h1.trans hsq
  have hrel : (Nat.fib (2 * r - 1) : ℤ) = (Nat.fib (2 * r + 1) : ℤ) - (Nat.fib (2 * r) : ℤ) := by
    have : Nat.fib (2 * r + 1) = Nat.fib (2 * r - 1) + Nat.fib (2 * r) := by
      rw [show 2 * r + 1 = (2 * r - 1) + 2 by omega, Nat.fib_add_two, show 2 * r - 1 + 1 = 2 * r by omega]
    omega
  rw [hrel]
  simpa using h2r1.sub h2r

private lemma fib_neg_one_of_mod {n r z : ℕ} (hr : n ∣ Nat.fib r) (hodd : r % 2 = 1)
    (hz4 : z % 4 = 1) (hzr : (z : ℤ) ≡ -1 [ZMOD (r : ℤ)]) :
    (Nat.fib z : ℤ) ≡ -1 [ZMOD (n : ℤ)] := by
  have hr1 : 1 ≤ r := by omega
  have hmod : z % (4 * r) = 2 * r - 1 := by
    have hd4 : (4 : ℤ) ∣ (z : ℤ) - (2 * r - 1 : ℕ) := by
      have : (2 * r - 1 : ℕ) % 4 = 1 := by omega
      omega
    have hdr : (r : ℤ) ∣ (z : ℤ) - (2 * r - 1 : ℕ) := by
      have h1 : (r : ℤ) ∣ (z : ℤ) + 1 := by
        have := Int.modEq_iff_dvd.mp hzr
        simpa [sub_neg_eq_add] using dvd_neg.mpr this
      have h2 : (z : ℤ) - (2 * r - 1 : ℕ) = ((z : ℤ) + 1) - 2 * (r : ℤ) := by omega
      rw [h2]
      exact dvd_sub h1 (dvd_mul_left _ _)
    have hcop : IsCoprime (4 : ℤ) (r : ℤ) := by
      exact_mod_cast (show Nat.Coprime 4 r by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_left 2)
    have hd4r : (4 * r : ℤ) ∣ (z : ℤ) - (2 * r - 1 : ℕ) := hcop.mul_dvd hd4 hdr
    have hlt : 2 * r - 1 < 4 * r := by omega
    have hme : (z : ℤ) ≡ (2 * r - 1 : ℕ) [ZMOD (4 * r : ℕ)] := by
      rw [Int.modEq_iff_dvd]
      simpa using dvd_neg.mpr hd4r
    have heq : z % (4 * r) = (2 * r - 1) % (4 * r) := Int.natCast_modEq_iff.mp hme
    rwa [Nat.mod_eq_of_lt hlt] at heq
  have hcong := fib_congr_four_mul hr (show z % (4 * r) = (2 * r - 1) % (4 * r) by
    rw [hmod, Nat.mod_eq_of_lt (by omega)])
  have hzeq : (Nat.fib z : ℤ) ≡ (Nat.fib (2 * r - 1) : ℤ) [ZMOD (n : ℤ)] :=
    Int.natCast_modEq_iff.mpr hcong
  exact hzeq.trans (fib_two_mul_sub_one_zmod hr hodd)

-- ============================================================================
-- Section 3: Rank of apparition `rank n` and its arithmetic properties
-- ============================================================================

private lemma exists_pos_dvd_fib (n : ℕ) (hn : 0 < n) : ∃ k > 0, n ∣ Nat.fib k := by
  let f : Fin (n * n + 1) → Fin n × Fin n :=
    fun i => (⟨Nat.fib i.1 % n, Nat.mod_lt _ hn⟩, ⟨Nat.fib (i.1 + 1) % n, Nat.mod_lt _ hn⟩)
  have hcard : Fintype.card (Fin n × Fin n) < Fintype.card (Fin (n * n + 1)) := by
    simp [Fintype.card_prod]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  have h0 : (Nat.fib i.1 : ℤ) ≡ (Nat.fib j.1 : ℤ) [ZMOD (n : ℤ)] :=
    Int.natCast_modEq_iff.mpr (show Nat.fib i.1 % n = Nat.fib j.1 % n from congrArg (fun p => p.1.1) hfeq)
  have h1 : (Nat.fib (i.1 + 1) : ℤ) ≡ (Nat.fib (j.1 + 1) : ℤ) [ZMOD (n : ℤ)] :=
    Int.natCast_modEq_iff.mpr (show Nat.fib (i.1 + 1) % n = Nat.fib (j.1 + 1) % n from congrArg (fun p => p.2.1) hfeq)
  have hback : ∀ t ≤ i.1,
      (Nat.fib (i.1 - t) : ℤ) ≡ (Nat.fib (j.1 - t) : ℤ) [ZMOD (n : ℤ)] ∧
      (Nat.fib (i.1 - t + 1) : ℤ) ≡ (Nat.fib (j.1 - t + 1) : ℤ) [ZMOD (n : ℤ)] := by
    intro t
    induction t with
    | zero => intro _; exact ⟨h0, h1⟩
    | succ t ih =>
      intro ht
      obtain ⟨ha, hb⟩ := ih (by omega)
      have hia : (Nat.fib (i.1 - (t + 1)) : ℤ) = (Nat.fib (i.1 - t + 1) : ℤ) - (Nat.fib (i.1 - t) : ℤ) := by
        have : Nat.fib (i.1 - t + 1) = Nat.fib (i.1 - (t + 1)) + Nat.fib (i.1 - t) := by
          rw [show i.1 - t + 1 = (i.1 - (t + 1)) + 2 by omega, Nat.fib_add_two,
              show i.1 - (t + 1) + 1 = i.1 - t by omega]
        omega
      have hja : (Nat.fib (j.1 - (t + 1)) : ℤ) = (Nat.fib (j.1 - t + 1) : ℤ) - (Nat.fib (j.1 - t) : ℤ) := by
        have : Nat.fib (j.1 - t + 1) = Nat.fib (j.1 - (t + 1)) + Nat.fib (j.1 - t) := by
          rw [show j.1 - t + 1 = (j.1 - (t + 1)) + 2 by omega, Nat.fib_add_two,
              show j.1 - (t + 1) + 1 = j.1 - t by omega]
        omega
      refine ⟨?_, ?_⟩
      · rw [hia, hja]; exact hb.sub ha
      · rw [show i.1 - (t + 1) + 1 = i.1 - t by omega, show j.1 - (t + 1) + 1 = j.1 - t by omega]
        exact ha
  have hzero := (hback i.1 le_rfl).1
  rw [Nat.sub_self, Nat.fib_zero, Nat.cast_zero] at hzero
  refine ⟨j.1 - i.1, by omega, ?_⟩
  exact Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp hzero.symm)

open Classical in
private noncomputable def rank (n : ℕ) : ℕ :=
  if h : ∃ k > 0, n ∣ Nat.fib k then Nat.find h else 1

private lemma rank_pos {n : ℕ} (hn : 0 < n) : 0 < rank n := by
  unfold rank
  rw [dif_pos (exists_pos_dvd_fib n hn)]
  exact (Nat.find_spec (exists_pos_dvd_fib n hn)).1

private lemma dvd_fib_rank {n : ℕ} (hn : 0 < n) : n ∣ Nat.fib (rank n) := by
  unfold rank
  rw [dif_pos (exists_pos_dvd_fib n hn)]
  exact (Nat.find_spec (exists_pos_dvd_fib n hn)).2

private lemma dvd_fib_iff_rank_dvd {n : ℕ} (hn : 0 < n) (x : ℕ) :
    n ∣ Nat.fib x ↔ rank n ∣ x := by
  constructor
  · intro hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact dvd_zero _
    · have hg : n ∣ Nat.fib (Nat.gcd (rank n) x) := by
        rw [Nat.fib_gcd]
        exact Nat.dvd_gcd (dvd_fib_rank hn) hx
      have hgpos : 0 < Nat.gcd (rank n) x := Nat.gcd_pos_of_pos_right _ hxpos
      have hle : rank n ≤ Nat.gcd (rank n) x := by
        unfold rank at hgpos hg ⊢
        rw [dif_pos (exists_pos_dvd_fib n hn)] at hgpos hg ⊢
        exact Nat.find_min' _ ⟨hgpos, hg⟩
      have hge : Nat.gcd (rank n) x ≤ rank n := Nat.gcd_le_left _ (rank_pos hn)
      have heq : Nat.gcd (rank n) x = rank n := le_antisymm hge hle
      rw [← heq]
      exact Nat.gcd_dvd_right _ _
  · intro h
    exact dvd_trans (dvd_fib_rank hn) (Nat.fib_dvd _ _ h)

private lemma rank_dvd_of_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) :
    rank a ∣ rank b :=
  (dvd_fib_iff_rank_dvd ha _).mp (dvd_trans h (dvd_fib_rank hb))

private lemma rank_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rank (Nat.lcm a b) = Nat.lcm (rank a) (rank b) := by
  have hlcm_pos : 0 < Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha.ne' hb.ne')
  apply Nat.dvd_antisymm
  · rw [← dvd_fib_iff_rank_dvd hlcm_pos]
    exact Nat.lcm_dvd
      ((dvd_fib_iff_rank_dvd ha _).mpr (Nat.dvd_lcm_left _ _))
      ((dvd_fib_iff_rank_dvd hb _).mpr (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd
      (rank_dvd_of_dvd ha hlcm_pos (Nat.dvd_lcm_left _ _))
      (rank_dvd_of_dvd hb hlcm_pos (Nat.dvd_lcm_right _ _))

private lemma rank_gt_one {n : ℕ} (hn : 1 < n) : 1 < rank n := by
  have hpos := rank_pos (by omega : 0 < n)
  by_contra h
  have hr1 : rank n = 1 := by omega
  have := dvd_fib_rank (by omega : 0 < n)
  rw [hr1, Nat.fib_one] at this
  have := Nat.le_of_dvd (by decide) this
  omega

private lemma rank_2 : rank 2 = 3 := by
  have hd : rank 2 ∣ 3 := (dvd_fib_iff_rank_dvd (by decide) 3).mp (by decide)
  have hgt := rank_gt_one (by decide : 1 < 2)
  have hle := Nat.le_of_dvd (by decide) hd
  have hne2 : rank 2 ≠ 2 := by
    intro h; have := dvd_fib_rank (by decide : 0 < 2); rw [h] at this; revert this; decide
  omega

private lemma rank_3 : rank 3 = 4 := by
  have hd : rank 3 ∣ 4 := (dvd_fib_iff_rank_dvd (by decide) 4).mp (by decide)
  have hgt := rank_gt_one (by decide : 1 < 3)
  have hle := Nat.le_of_dvd (by decide) hd
  have hne2 : rank 3 ≠ 2 := by
    intro h; have := dvd_fib_rank (by decide : 0 < 3); rw [h] at this; revert this; decide
  have hne3 : rank 3 ≠ 3 := by
    intro h; have := dvd_fib_rank (by decide : 0 < 3); rw [h] at this; revert this; decide
  omega

private lemma rank_4 : rank 4 = 6 := by
  have hd : rank 4 ∣ 6 := (dvd_fib_iff_rank_dvd (by decide) 6).mp (by decide)
  have hgt := rank_gt_one (by decide : 1 < 4)
  have hle := Nat.le_of_dvd (by decide) hd
  have hne2 : rank 4 ≠ 2 := by
    intro h; have := dvd_fib_rank (by decide : 0 < 4); rw [h] at this; revert this; decide
  have hne3 : rank 4 ≠ 3 := by
    intro h; have := dvd_fib_rank (by decide : 0 < 4); rw [h] at this; revert this; decide
  have hne4 : rank 4 ≠ 4 := by
    intro h; have := dvd_fib_rank (by decide : 0 < 4); rw [h] at this; revert this; decide
  have hne5 : rank 4 ≠ 5 := by
    intro h; have := dvd_fib_rank (by decide : 0 < 4); rw [h] at this; revert this; decide
  omega

private lemma rank_6 : rank 6 = 12 := by
  rw [show (6 : ℕ) = Nat.lcm 2 3 by decide, rank_lcm (by decide) (by decide), rank_2, rank_3]
  decide

private lemma rank_12 : rank 12 = 12 := by
  rw [show (12 : ℕ) = Nat.lcm 4 3 by decide, rank_lcm (by decide) (by decide), rank_4, rank_3]
  decide

private lemma rank_pow_two_dvd (k : ℕ) : rank (2 ^ k) ∣ 3 * 2 ^ k := by
  rw [← dvd_fib_iff_rank_dvd (by positivity)]
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have h2m := fib_two_mul_int (3 * 2 ^ (k + 1))
      rw [show 2 * (3 * 2 ^ (k + 1)) = 3 * 2 ^ (k + 2) by ring] at h2m
      have hdiv : (2 ^ (k + 1) : ℤ) ∣ (Nat.fib (3 * 2 ^ (k + 1)) : ℤ) := Int.ofNat_dvd.mpr ih
      have heven : (2 : ℤ) ∣ 2 * (Nat.fib (3 * 2 ^ (k + 1) + 1) : ℤ) - (Nat.fib (3 * 2 ^ (k + 1)) : ℤ) := by
        have h2 : (2 : ℤ) ∣ (Nat.fib (3 * 2 ^ (k + 1)) : ℤ) :=
          dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdiv
        exact dvd_sub (dvd_mul_right 2 _) h2
      have hmul : (2 ^ (k + 2) : ℤ) ∣ (Nat.fib (3 * 2 ^ (k + 2)) : ℤ) := by
        rw [h2m, show (2 ^ (k + 2) : ℤ) = (2 ^ (k + 1) : ℤ) * 2 by ring]
        exact mul_dvd_mul hdiv heven
      exact Int.ofNat_dvd.mp hmul

private lemma rank_pow_three_dvd (k : ℕ) : rank (3 ^ k) ∣ 4 * 3 ^ k := by
  rw [← dvd_fib_iff_rank_dvd (by positivity)]
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have h3m := fib_three_mul_int (4 * 3 ^ (k + 1))
      rw [show 3 * (4 * 3 ^ (k + 1)) = 4 * 3 ^ (k + 2) by ring] at h3m
      have hdiv : (3 ^ (k + 1) : ℤ) ∣ (Nat.fib (4 * 3 ^ (k + 1)) : ℤ) := Int.ofNat_dvd.mpr ih
      have h3 : (3 : ℤ) ∣ 5 * (Nat.fib (4 * 3 ^ (k + 1)) : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ (4 * 3 ^ (k + 1)) := by
        have h3f : (3 : ℤ) ∣ (Nat.fib (4 * 3 ^ (k + 1)) : ℤ) :=
          dvd_trans (dvd_pow_self (3 : ℤ) (by omega)) hdiv
        exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h3f (by decide)) 5) (dvd_mul_right 3 _)
      have hmul : (3 ^ (k + 2) : ℤ) ∣ (Nat.fib (4 * 3 ^ (k + 2)) : ℤ) := by
        rw [h3m, show (3 ^ (k + 2) : ℤ) = (3 ^ (k + 1) : ℤ) * 3 by ring]
        exact mul_dvd_mul hdiv h3
      exact Int.ofNat_dvd.mp hmul

private lemma pow_five_exact_fib (a : ℕ) :
    5 ^ a ∣ Nat.fib (5 ^ a) ∧ ¬ (5 ^ (a + 1) ∣ Nat.fib (5 ^ a)) := by
  induction a with
  | zero => decide
  | succ a ih =>
    obtain ⟨hd, hnd⟩ := ih
    have h5m := fib_five_mul_int (5 ^ a)
    rw [show 5 * 5 ^ a = 5 ^ (a + 1) by ring] at h5m
    have hdivZ : (5 ^ a : ℤ) ∣ (Nat.fib (5 ^ a) : ℤ) := Int.ofNat_dvd.mpr hd
    have h5fac : (5 : ℤ) ∣ 25 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 25 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 5 := by
      refine ⟨5 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 5 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 1, by ring⟩
    refine ⟨?_, ?_⟩
    · have hmul : (5 ^ (a + 1) : ℤ) ∣ (Nat.fib (5 ^ (a + 1)) : ℤ) := by
        rw [h5m, show (5 ^ (a + 1) : ℤ) = (5 ^ a : ℤ) * 5 by ring]
        exact mul_dvd_mul hdivZ h5fac
      exact Int.ofNat_dvd.mp hmul
    · intro hbad
      have hbadZ : (5 ^ (a + 2) : ℤ) ∣ (Nat.fib (5 ^ (a + 1)) : ℤ) := Int.ofNat_dvd.mpr hbad
      rw [h5m] at hbadZ
      set M : ℤ := 5 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 5 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 1
      have hEq : 25 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 25 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 5 = 5 * M := by
        dsimp [M]; ring
      rw [hEq, show (5 ^ (a + 2) : ℤ) = 5 * 5 ^ (a + 1) by ring] at hbadZ
      have hdiv2 : (5 ^ (a + 1) : ℤ) ∣ (Nat.fib (5 ^ a) : ℤ) * M := by
        obtain ⟨q, hq⟩ := hbadZ
        exact ⟨q, by linarith⟩
      have hcop : IsCoprime (5 ^ (a + 1) : ℤ) M := by
        apply IsCoprime.pow_left
        refine ⟨-(Nat.fib (5 ^ a) : ℤ) ^ 4 - (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2, 1, ?_⟩
        dsimp [M]; ring
      exact hnd (Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_right hdiv2))

private lemma rank_pow_five (a : ℕ) : rank (5 ^ a) = 5 ^ a := by
  have hd : rank (5 ^ a) ∣ 5 ^ a :=
    (dvd_fib_iff_rank_dvd (by positivity) _).mp (pow_five_exact_fib a).1
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  by_cases hlt : k < a
  · exfalso
    have hdiv : 5 ^ a ∣ Nat.fib (5 ^ k) := by rw [← hk]; exact dvd_fib_rank (by positivity)
    have hsub : 5 ^ (k + 1) ∣ 5 ^ a := Nat.pow_dvd_pow 5 (by omega)
    exact (pow_five_exact_fib k).2 (dvd_trans hsub hdiv)
  · have : k = a := by omega
    rw [hk, this]

private lemma rank_24_pow_five (a : ℕ) :
    Nat.fib (24 * 5 ^ a) % (24 * 5 ^ a) = 0 ∧
    ∀ x y : ℕ, x % (24 * 5 ^ a) = y % (24 * 5 ^ a) →
      Nat.fib x % (24 * 5 ^ a) = Nat.fib y % (24 * 5 ^ a) := by
  have h24 : ∀ x y : ℕ, x % 24 = y % 24 → Nat.fib x % 24 = Nat.fib y % 24 := by
    have h24_1 : 24 ∣ Nat.fib 24 := by decide
    have h24_2 : Nat.fib 25 % 24 = 1 := by decide
    have step : ∀ k, Nat.fib (k + 24) % 24 = Nat.fib k % 24 := by
      intro k
      have h := fib_add_mul_zmod h24_1 k
      have h1 : (Nat.fib 25 : ℤ) ≡ 1 [ZMOD (24 : ℤ)] := by
        exact Int.natCast_modEq_iff.mpr (by decide)
      have hm : (Nat.fib (k + 24) : ℤ) ≡ (Nat.fib k : ℤ) [ZMOD (24 : ℤ)] := by
        simpa using h.trans (h1.mul_right _)
      exact Int.natCast_modEq_iff.mp hm
    intro x y hxy
    have loop : ∀ q r, Nat.fib (r + q * 24) % 24 = Nat.fib r % 24 := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih => intro r; rw [show r + (q + 1) * 24 = (r + q * 24) + 24 by ring]; exact (step _).trans (ih r)
    have hx := loop (x / 24) (x % 24)
    have hy := loop (y / 24) (y % 24)
    rw [show x % 24 + x / 24 * 24 = x by omega] at hx
    rw [show y % 24 + y / 24 * 24 = y by omega] at hy
    rw [hx, hy, hxy]
  have h5 : ∀ x y : ℕ, x % (4 * 5 ^ a) = y % (4 * 5 ^ a) → Nat.fib x % (5 ^ a) = Nat.fib y % (5 ^ a) :=
    fun x y hxy => fib_congr_four_mul (pow_five_exact_fib a).1 hxy
  have hper : ∀ x y : ℕ, x % (24 * 5 ^ a) = y % (24 * 5 ^ a) →
      Nat.fib x % (24 * 5 ^ a) = Nat.fib y % (24 * 5 ^ a) := by
    intro x y hxy
    have hx24 : x % 24 = y % 24 := by
      have : (x % (24 * 5 ^ a)) % 24 = (y % (24 * 5 ^ a)) % 24 := congrArg (· % 24) hxy
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right 24 _), Nat.mod_mod_of_dvd _ (dvd_mul_right 24 _)] at this
    have hx5 : x % (4 * 5 ^ a) = y % (4 * 5 ^ a) := by
      have hd : 4 * 5 ^ a ∣ 24 * 5 ^ a := ⟨6, by ring⟩
      have : (x % (24 * 5 ^ a)) % (4 * 5 ^ a) = (y % (24 * 5 ^ a)) % (4 * 5 ^ a) := congrArg (· % (4 * 5 ^ a)) hxy
      rwa [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd] at this
    have hc24 : Nat.fib x ≡ Nat.fib y [MOD 24] := h24 x y hx24
    have hc5 : Nat.fib x ≡ Nat.fib y [MOD 5 ^ a] := h5 x y hx5
    have hcop : Nat.Coprime 24 (5 ^ a) :=
      (show Nat.Coprime 24 5 by decide).pow_right a
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc24, hc5⟩
  refine ⟨?_, hper⟩
  simpa using hper (24 * 5 ^ a) 0 (by simp)

-- ============================================================================
-- Section 4: Coprime-to-6 invariant along `iterRank` vs Pisano chain `c`
-- ============================================================================

private noncomputable def iterRank : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => rank (iterRank m n)

private lemma iterRank_pos (m : ℕ) {n : ℕ} (hn : 0 < n) : 0 < iterRank m n := by
  induction m with
  | zero => exact hn
  | succ m ih => exact rank_pos ih

private lemma dvd_iterFib_iff_iterRank_dvd (m : ℕ) {n : ℕ} (hn : 0 < n) (x : ℕ) :
    n ∣ iterFib m x ↔ iterRank m n ∣ x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [iterFib_inner]
    exact (ih (Nat.fib x)).trans (dvd_fib_iff_rank_dvd (iterRank_pos m hn) x)

private def SameCoprime6 (a b : ℕ) : Prop :=
  ∀ k : ℕ, Nat.Coprime k 6 → (k ∣ a ↔ k ∣ b)

private lemma split_23 (n : ℕ) (hn : 0 < n) :
    ∃ u v m : ℕ, 0 < m ∧ Nat.Coprime m 6 ∧ n = 2 ^ u * 3 ^ v * m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨q, rfl⟩ := h2
      obtain ⟨u, v, m, hm, hcop, hq⟩ := ih q (by omega) (by omega)
      exact ⟨u + 1, v, m, hm, hcop, by rw [hq]; ring⟩
    · by_cases h3 : 3 ∣ n
      · obtain ⟨q, rfl⟩ := h3
        obtain ⟨u, v, m, hm, hcop, hq⟩ := ih q (by omega) (by omega)
        exact ⟨u, v + 1, m, hm, hcop, by rw [hq]; ring⟩
      · refine ⟨0, 0, n, hn, ?_, by ring⟩
        have hc2 : Nat.Coprime n 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
        have hc3 : Nat.Coprime n 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
        exact hc2.mul_right hc3

private lemma sameCoprime6_rank {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : SameCoprime6 a b) :
    SameCoprime6 (rank a) (rank b) := by
  obtain ⟨ua, va, ma, hma, hca, rfl⟩ := split_23 a ha
  obtain ⟨ub, vb, mb, hmb, hcb, rfl⟩ := split_23 b hb
  have hmeq : ma = mb := by
    apply Nat.dvd_antisymm
    · have h1 : ma ∣ 2 ^ ub * 3 ^ vb * mb := (h ma hca).mp (dvd_mul_left ma _)
      have hcop : Nat.Coprime ma (2 ^ ub * 3 ^ vb) :=
        ((hca.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right ub).mul_right
        ((hca.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right vb)
      exact hcop.dvd_of_dvd_mul_left h1
    · have h1 : mb ∣ 2 ^ ua * 3 ^ va * ma := (h mb hcb).mpr (dvd_mul_left mb _)
      have hcop : Nat.Coprime mb (2 ^ ua * 3 ^ va) :=
        ((hcb.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right ua).mul_right
        ((hcb.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right va)
      exact hcop.dvd_of_dvd_mul_left h1
  subst hmeq
  have rank_split : ∀ u v, SameCoprime6 (rank (2 ^ u * 3 ^ v * ma)) (rank ma) := by
    intro u v
    have hcop23 : Nat.Coprime (2 ^ u) (3 ^ v) := (by decide : Nat.Coprime 2 3).pow u v
    have hcop23m : Nat.Coprime (2 ^ u * 3 ^ v) ma :=
      (((hca.symm.coprime_dvd_left (by decide : 2 ∣ 6)).pow_left u).mul_left
       ((hca.symm.coprime_dvd_left (by decide : 3 ∣ 6)).pow_left v))
    have hlcm : 2 ^ u * 3 ^ v * ma = Nat.lcm (Nat.lcm (2 ^ u) (3 ^ v)) ma := by
      rw [hcop23.lcm_eq_mul, hcop23m.lcm_eq_mul]
    rw [hlcm, rank_lcm (by positivity) hma, rank_lcm (by positivity) (by positivity)]
    intro k hk
    have hk2 : Nat.Coprime k (rank (2 ^ u)) := by
      have hd := rank_pow_two_dvd u
      have hc : Nat.Coprime k (3 * 2 ^ u) :=
        (hk.coprime_dvd_right (by decide : 3 ∣ 6)).mul_right
        ((hk.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right u)
      exact hc.coprime_dvd_right hd
    have hk3 : Nat.Coprime k (rank (3 ^ v)) := by
      have hd := rank_pow_three_dvd v
      have hc : Nat.Coprime k (4 * 3 ^ v) :=
        ((hk.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right 2).mul_right
        ((hk.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right v)
      exact hc.coprime_dvd_right hd
    have hk23 : Nat.Coprime k (Nat.lcm (rank (2 ^ u)) (rank (3 ^ v))) :=
      (hk2.mul_right hk3).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
    constructor
    · intro hdiv
      exact hk23.dvd_of_dvd_mul_left (dvd_trans hdiv (Nat.lcm_dvd_mul _ _))
    · intro hdiv
      exact dvd_trans hdiv (Nat.dvd_lcm_right _ _)
  intro k hk
  exact (rank_split ua va k hk).trans (rank_split ub vb k hk).symm

private lemma pisano_between {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : ∀ x y : ℕ, x % p = y % p → Nat.fib x % n = Nat.fib y % n)
    (hmin : ∀ t : ℕ, 0 < t → (∀ x y : ℕ, x % t = y % t → Nat.fib x % n = Nat.fib y % n) → p ≤ t) :
    rank n ∣ p ∧ p ∣ 4 * rank n := by
  constructor
  · rw [← dvd_fib_iff_rank_dvd hn]
    have h0 := hper p 0 (by simp)
    rw [Nat.fib_zero, Nat.zero_mod] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  · by_contra hnd
    set r := (4 * rank n) % p
    have hrpos : 0 < r := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hrlt : r < p := Nat.mod_lt _ hp
    have hrper : ∀ x y : ℕ, x % r = y % r → Nat.fib x % n = Nat.fib y % n := by
      have step : ∀ a, Nat.fib (a + r) % n = Nat.fib a % n := by
        intro a
        have h1 : Nat.fib (a + 4 * rank n) % n = Nat.fib a % n :=
          fib_period_four_mul (dvd_fib_rank hn) a
        have h2 : Nat.fib (a + 4 * rank n) % n = Nat.fib (a + r) % n := by
          apply hper
          dsimp [r]
          rw [Nat.add_mod, Nat.add_mod a, Nat.mod_mod]
        exact h2.symm.trans h1
      intro x y hxy
      have loop : ∀ q a, Nat.fib (a + q * r) % n = Nat.fib a % n := by
        intro q; induction q with
        | zero => intro a; simp
        | succ q ih => intro a; rw [show a + (q + 1) * r = (a + q * r) + r by ring]; exact (step _).trans (ih a)
      have hx := loop (x / r) (x % r)
      have hy := loop (y / r) (y % r)
      rw [Nat.mod_add_div' x r] at hx
      rw [Nat.mod_add_div' y r] at hy
      rw [hx, hy, hxy]
    have hle := hmin r hrpos hrper
    omega

-- ============================================================================
-- Section 5: Orbits mod 24 and mod 5^a for the odd-rank case
-- ============================================================================

private lemma fib_mod24_closed {x : ℕ} (hx : x % 24 = 1 ∨ x % 24 = 13 ∨ x % 24 = 17) :
    Nat.fib x % 24 = 1 ∨ Nat.fib x % 24 = 13 ∨ Nat.fib x % 24 = 17 := by
  have hper := (rank_24_pow_five 0).2
  simp only [pow_zero, mul_one] at hper
  rcases hx with h | h | h
  · left; rw [hper x 1 (by omega)]; decide
  · right; right; rw [hper x 13 (by omega)]; decide
  · right; left; rw [hper x 17 (by omega)]; decide

private lemma pow5_mod4 (a : ℕ) : 5 ^ a % 4 = 1 := by
  induction a with
  | zero => simp
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow25_mod3 (t : ℕ) : (5 ^ 2) ^ t % 3 = 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; decide

private lemma iterFib_good_orbit (k a : ℕ) (y : ℕ)
    (h24 : y % 24 = 1 ∨ y % 24 = 13 ∨ y % 24 = 17)
    (h5 : (y : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)]) :
    (iterFib k y % 24 = 1 ∨ iterFib k y % 24 = 13 ∨ iterFib k y % 24 = 17) ∧
    (iterFib k y : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)] := by
  induction k with
  | zero => exact ⟨h24, h5⟩
  | succ k ih =>
    obtain ⟨ih24, ih5⟩ := ih
    change (Nat.fib (iterFib k y) % 24 = 1 ∨ Nat.fib (iterFib k y) % 24 = 13 ∨ Nat.fib (iterFib k y) % 24 = 17) ∧
      (Nat.fib (iterFib k y) : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)]
    refine ⟨fib_mod24_closed ih24, ?_⟩
    have hz4 : iterFib k y % 4 = 1 := by omega
    have hodd : 5 ^ a % 2 = 1 := by
      have : Odd (5 ^ a) := (by decide : Odd 5).pow
      exact Nat.odd_iff.mp this
    exact fib_neg_one_of_mod (pow_five_exact_fib a).1 hodd hz4 ih5

private lemma orbit_shift_6 (k a : ℕ) (hk : 1 ≤ k) :
    (iterFib k (1 + 6 * 5 ^ a) % 24 = 1 ∨ iterFib k (1 + 6 * 5 ^ a) % 24 = 13 ∨
      iterFib k (1 + 6 * 5 ^ a) % 24 = 17) ∧
    (iterFib k (1 + 6 * 5 ^ a) : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iterFib_inner]
  apply iterFib_good_orbit j a
  · have h5m : 5 ^ a % 4 = 1 := pow5_mod4 a
    have hmod24 : (1 + 6 * 5 ^ a) % 24 = 7 := by omega
    right; left
    have hper := (rank_24_pow_five 0).2
    simp only [pow_zero, mul_one] at hper
    rw [hper _ 7 (by omega)]; decide
  · have h5a : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by decide)
    have hmod45 : (1 + 6 * 5 ^ a) % (4 * 5 ^ a) = 1 + 2 * 5 ^ a := by
      have : 1 + 6 * 5 ^ a = (1 + 2 * 5 ^ a) + 4 * 5 ^ a := by ring
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hcong := fib_congr_four_mul (pow_five_exact_fib a).1 (show (1 + 6 * 5 ^ a) % (4 * 5 ^ a) =
        (1 + 2 * 5 ^ a) % (4 * 5 ^ a) by rw [hmod45, Nat.mod_eq_of_lt (by omega)])
    have h1 : (Nat.fib (1 + 6 * 5 ^ a) : ℤ) ≡ (Nat.fib (1 + 2 * 5 ^ a) : ℤ) [ZMOD (5 ^ a : ℤ)] :=
      Int.natCast_modEq_iff.mpr hcong
    have h2 := fib_add_j_mul_zmod (pow_five_exact_fib a).1 2 1
    simp only [Nat.fib_one, Nat.cast_one, mul_one] at h2
    have hsq := fib_succ_sq_zmod (pow_five_exact_fib a).1
    have hodd : 5 ^ a % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 5).pow)
    have hneg : (-1 : ℤ) ^ (5 ^ a) = -1 := by
      obtain ⟨t, ht⟩ : ∃ t, 5 ^ a = 2 * t + 1 := ⟨5 ^ a / 2, by omega⟩
      rw [ht, pow_succ, pow_mul]; norm_num
    rw [hneg] at hsq
    exact h1.trans (h2.trans hsq)

private lemma orbit_shift_8_even (k a : ℕ) (ha : 1 ≤ a) (heven : a % 2 = 0) (hk : 2 ≤ k) :
    (iterFib k (2 + 8 * 5 ^ a) % 24 = 1 ∨ iterFib k (2 + 8 * 5 ^ a) % 24 = 13 ∨
      iterFib k (2 + 8 * 5 ^ a) % 24 = 17) ∧
    (iterFib k (2 + 8 * 5 ^ a) : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 = j + 1 + 1 by omega, iterFib_inner, iterFib_inner]
  set y1 := Nat.fib (2 + 8 * 5 ^ a)
  have h5mod3 : 5 ^ a % 3 = 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t := ⟨a / 2, by omega⟩
    rw [pow_mul]; exact pow25_mod3 t
  have hy1_24 : y1 % 24 = 7 := by
    have hper := (rank_24_pow_five 0).2
    simp only [pow_zero, mul_one] at hper
    dsimp [y1]
    rw [hper _ 10 (by omega)]; decide
  have hy1_5 : y1 % (5 ^ a) = 1 % (5 ^ a) := by
    dsimp [y1]
    have hcong := fib_congr_four_mul (pow_five_exact_fib a).1
      (show (2 + 8 * 5 ^ a) % (4 * 5 ^ a) = 2 % (4 * 5 ^ a) by
        rw [show 2 + 8 * 5 ^ a = 2 + 2 * (4 * 5 ^ a) by ring, Nat.add_mul_mod_self_right])
    simpa only [Nat.fib_two] using hcong
  apply iterFib_good_orbit j a
  · right; left
    have hper := (rank_24_pow_five 0).2
    simp only [pow_zero, mul_one] at hper
    rw [hper y1 7 (by omega)]; decide
  · have h5a : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by decide)
    have hy1_45 : y1 % (4 * 5 ^ a) = 1 + 2 * 5 ^ a := by
      have hd4 : (4 : ℤ) ∣ (y1 : ℤ) - (1 + 2 * 5 ^ a : ℕ) := by
        have hodd : 5 ^ a % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 5).pow)
        omega
      have hd5 : (5 ^ a : ℤ) ∣ (y1 : ℤ) - (1 + 2 * 5 ^ a : ℕ) := by
        have h1 : (y1 : ℤ) ≡ (1 : ℕ) [ZMOD (5 ^ a : ℕ)] := Int.natCast_modEq_iff.mpr hy1_5
        have h2 : (5 ^ a : ℤ) ∣ (y1 : ℤ) - 1 := by
          simpa using Int.modEq_iff_dvd.mp h1.symm
        have h3 : (y1 : ℤ) - (1 + 2 * 5 ^ a : ℕ) = ((y1 : ℤ) - 1) - 2 * (5 ^ a : ℤ) := by push_cast; ring
        rw [h3]; exact dvd_sub h2 (dvd_mul_left _ _)
      have hcop : IsCoprime (4 : ℤ) (5 ^ a : ℤ) := by
        exact_mod_cast (show Nat.Coprime 4 (5 ^ a) from (by decide : Nat.Coprime 4 5).pow_right a)
      have hd45 : (4 * 5 ^ a : ℤ) ∣ (y1 : ℤ) - (1 + 2 * 5 ^ a : ℕ) := hcop.mul_dvd hd4 hd5
      have hme : (y1 : ℤ) ≡ (1 + 2 * 5 ^ a : ℕ) [ZMOD (4 * 5 ^ a : ℕ)] := by
        rw [Int.modEq_iff_dvd]; simpa using dvd_neg.mpr hd45
      have heq : y1 % (4 * 5 ^ a) = (1 + 2 * 5 ^ a) % (4 * 5 ^ a) := Int.natCast_modEq_iff.mp hme
      exact heq.trans (Nat.mod_eq_of_lt (by omega))
    have hcong := fib_congr_four_mul (pow_five_exact_fib a).1
      (show y1 % (4 * 5 ^ a) = (1 + 2 * 5 ^ a) % (4 * 5 ^ a) by
        rw [hy1_45, Nat.mod_eq_of_lt (by omega)])
    have h1 : (Nat.fib y1 : ℤ) ≡ (Nat.fib (1 + 2 * 5 ^ a) : ℤ) [ZMOD (5 ^ a : ℤ)] :=
      Int.natCast_modEq_iff.mpr hcong
    have h2 := fib_add_j_mul_zmod (pow_five_exact_fib a).1 2 1
    simp only [Nat.fib_one, Nat.cast_one, mul_one] at h2
    have hsq := fib_succ_sq_zmod (pow_five_exact_fib a).1
    have hneg : (-1 : ℤ) ^ (5 ^ a) = -1 := by
      have hodd : 5 ^ a % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 5).pow)
      obtain ⟨t, ht⟩ : ∃ t, 5 ^ a = 2 * t + 1 := ⟨5 ^ a / 2, by omega⟩
      rw [ht, pow_succ, pow_mul]; norm_num
    rw [hneg] at hsq
    exact h1.trans (h2.trans hsq)

private lemma orbit_shift_8_odd (k a : ℕ) (ha : 1 ≤ a) (hodd_a : a % 2 = 1) (hk : 3 ≤ k) :
    (iterFib k (4 + 8 * 5 ^ a) % 24 = 1 ∨ iterFib k (4 + 8 * 5 ^ a) % 24 = 13 ∨
      iterFib k (4 + 8 * 5 ^ a) % 24 = 17) ∧
    (iterFib k (4 + 8 * 5 ^ a) : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rw [show j + 3 = j + 1 + 1 + 1 by omega, iterFib_inner, iterFib_inner, iterFib_inner]
  have h5a : 5 ≤ 5 ^ a := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
  have h5mod3 : 5 ^ a % 3 = 2 := by
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t + 1 := ⟨a / 2, by omega⟩
    rw [pow_succ, pow_mul, Nat.mul_mod, pow25_mod3 t]
  have hper24 := (rank_24_pow_five 0).2
  simp only [pow_zero, mul_one] at hper24
  have hodd5 : 5 ^ a % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 5).pow)
  have hneg5 : (-1 : ℤ) ^ (5 ^ a) = -1 := by
    obtain ⟨t, ht⟩ : ∃ t, 5 ^ a = 2 * t + 1 := ⟨5 ^ a / 2, by omega⟩
    rw [ht, pow_succ, pow_mul]; norm_num
  have hcop45 : IsCoprime (4 : ℤ) (5 ^ a : ℤ) := by
    exact_mod_cast (show Nat.Coprime 4 (5 ^ a) from (by decide : Nat.Coprime 4 5).pow_right a)
  set y1 := Nat.fib (4 + 8 * 5 ^ a)
  have hy1_24 : y1 % 24 = 21 := by
    dsimp [y1]; rw [hper24 _ 20 (by omega)]; decide
  have hy1_5 : y1 % (5 ^ a) = 3 % (5 ^ a) := by
    dsimp [y1]
    have hcong := fib_congr_four_mul (pow_five_exact_fib a).1
      (show (4 + 8 * 5 ^ a) % (4 * 5 ^ a) = 4 % (4 * 5 ^ a) by
        rw [show 4 + 8 * 5 ^ a = 4 + 2 * (4 * 5 ^ a) by ring, Nat.add_mul_mod_self_right])
    simpa only [show Nat.fib 4 = 3 by decide] using hcong
  have hy1_45 : y1 % (4 * 5 ^ a) = 3 + 2 * 5 ^ a := by
    have hd4 : (4 : ℤ) ∣ (y1 : ℤ) - (3 + 2 * 5 ^ a : ℕ) := by omega
    have hd5 : (5 ^ a : ℤ) ∣ (y1 : ℤ) - (3 + 2 * 5 ^ a : ℕ) := by
      have h1 : (y1 : ℤ) ≡ (3 : ℕ) [ZMOD (5 ^ a : ℕ)] := Int.natCast_modEq_iff.mpr hy1_5
      have h2 : (5 ^ a : ℤ) ∣ (y1 : ℤ) - 3 := by
        simpa using Int.modEq_iff_dvd.mp h1.symm
      have h3 : (y1 : ℤ) - (3 + 2 * 5 ^ a : ℕ) = ((y1 : ℤ) - 3) - 2 * (5 ^ a : ℤ) := by push_cast; ring
      rw [h3]; exact dvd_sub h2 (dvd_mul_left _ _)
    have hme : (y1 : ℤ) ≡ (3 + 2 * 5 ^ a : ℕ) [ZMOD (4 * 5 ^ a : ℕ)] := by
      rw [Int.modEq_iff_dvd]; simpa using dvd_neg.mpr (hcop45.mul_dvd hd4 hd5)
    have heq : y1 % (4 * 5 ^ a) = (3 + 2 * 5 ^ a) % (4 * 5 ^ a) := Int.natCast_modEq_iff.mp hme
    exact heq.trans (Nat.mod_eq_of_lt (by omega))
  set y2 := Nat.fib y1
  have hy2_24 : y2 % 24 = 2 := by
    dsimp [y2]; rw [hper24 y1 21 (by omega)]; decide
  have hy2_5 : (y2 : ℤ) ≡ -2 [ZMOD (5 ^ a : ℤ)] := by
    have hcong := fib_congr_four_mul (pow_five_exact_fib a).1
      (show y1 % (4 * 5 ^ a) = (3 + 2 * 5 ^ a) % (4 * 5 ^ a) by
        rw [hy1_45, Nat.mod_eq_of_lt (by omega)])
    have h1 : (y2 : ℤ) ≡ (Nat.fib (3 + 2 * 5 ^ a) : ℤ) [ZMOD (5 ^ a : ℤ)] :=
      Int.natCast_modEq_iff.mpr hcong
    have h2 := fib_add_j_mul_zmod (pow_five_exact_fib a).1 2 3
    have hsq := fib_succ_sq_zmod (pow_five_exact_fib a).1
    rw [hneg5] at hsq
    exact h1.trans (h2.trans (by simpa [show Nat.fib 3 = 2 by decide] using hsq.mul_right (2 : ℤ)))
  have hy2_45 : y2 % (4 * 5 ^ a) = 4 * 5 ^ a - 2 := by
    have hd4 : (4 : ℤ) ∣ (y2 : ℤ) - (4 * 5 ^ a - 2 : ℕ) := by omega
    have hd5 : (5 ^ a : ℤ) ∣ (y2 : ℤ) - (4 * 5 ^ a - 2 : ℕ) := by
      have h1 : (5 ^ a : ℤ) ∣ (y2 : ℤ) + 2 := by
        simpa [sub_neg_eq_add] using dvd_neg.mpr (Int.modEq_iff_dvd.mp hy2_5)
      have h2 : (y2 : ℤ) - (4 * 5 ^ a - 2 : ℕ) = ((y2 : ℤ) + 2) - 4 * (5 ^ a : ℤ) := by
        rw [Nat.cast_sub (show 2 ≤ 4 * 5 ^ a by omega)]; push_cast; ring
      rw [h2]; exact dvd_sub h1 (dvd_mul_left _ _)
    have hme : (y2 : ℤ) ≡ (4 * 5 ^ a - 2 : ℕ) [ZMOD (4 * 5 ^ a : ℕ)] := by
      rw [Int.modEq_iff_dvd]; simpa using dvd_neg.mpr (hcop45.mul_dvd hd4 hd5)
    have heq : y2 % (4 * 5 ^ a) = (4 * 5 ^ a - 2) % (4 * 5 ^ a) := Int.natCast_modEq_iff.mp hme
    exact heq.trans (Nat.mod_eq_of_lt (by omega))
  set y3 := Nat.fib y2
  apply iterFib_good_orbit j a
  · left
    dsimp [y3]; rw [hper24 y2 2 (by omega)]; decide
  · have hcong := fib_congr_four_mul (pow_five_exact_fib a).1
      (show y2 % (4 * 5 ^ a) = (4 * 5 ^ a - 2) % (4 * 5 ^ a) by
        rw [hy2_45, Nat.mod_eq_of_lt (by omega)])
    have h1 : (y3 : ℤ) ≡ (Nat.fib (4 * 5 ^ a - 2) : ℤ) [ZMOD (5 ^ a : ℤ)] :=
      Int.natCast_modEq_iff.mpr hcong
    have h4r0 : (Nat.fib (4 * 5 ^ a) : ℤ) ≡ 0 [ZMOD (5 ^ a : ℤ)] := by
      simpa using fib_add_j_mul_zmod (pow_five_exact_fib a).1 4 0
    have h4r1 : (Nat.fib (4 * 5 ^ a + 1) : ℤ) ≡ 1 [ZMOD (5 ^ a : ℤ)] := by
      have h := fib_add_j_mul_zmod (pow_five_exact_fib a).1 4 1
      simp only [Nat.fib_one, Nat.cast_one, mul_one, add_comm 1 (4 * 5 ^ a)] at h
      have hsq := (fib_succ_sq_zmod (pow_five_exact_fib a).1).pow 2
      rw [← pow_mul, ← pow_mul] at hsq
      have hev : (-1 : ℤ) ^ (5 ^ a * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      rw [hev] at hsq
      exact h.trans hsq
    have hrel1 : (Nat.fib (4 * 5 ^ a - 1) : ℤ) =
        (Nat.fib (4 * 5 ^ a + 1) : ℤ) - (Nat.fib (4 * 5 ^ a) : ℤ) := by
      have h := Nat.fib_add_two (n := 4 * 5 ^ a - 1)
      rw [show 4 * 5 ^ a - 1 + 2 = 4 * 5 ^ a + 1 by omega, show 4 * 5 ^ a - 1 + 1 = 4 * 5 ^ a by omega] at h
      omega
    have hrel2 : (Nat.fib (4 * 5 ^ a - 2) : ℤ) =
        (Nat.fib (4 * 5 ^ a) : ℤ) - (Nat.fib (4 * 5 ^ a - 1) : ℤ) := by
      have h := Nat.fib_add_two (n := 4 * 5 ^ a - 2)
      rw [show 4 * 5 ^ a - 2 + 2 = 4 * 5 ^ a by omega, show 4 * 5 ^ a - 2 + 1 = 4 * 5 ^ a - 1 by omega] at h
      omega
    have h4rm2 : (Nat.fib (4 * 5 ^ a - 2) : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)] := by
      rw [hrel2, hrel1]
      simpa using h4r0.sub (h4r1.sub h4r0)
    exact h1.trans h4rm2

private lemma iterFib_zero (m : ℕ) : iterFib m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => change Nat.fib (iterFib m 0) = 0; rw [ih]; rfl

private lemma iterFib_one (m : ℕ) : iterFib m 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => change Nat.fib (iterFib m 1) = 1; rw [ih]; rfl

private lemma iterFib_two {m : ℕ} (hm : 1 ≤ m) : iterFib m 2 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [iterFib_inner]; exact iterFib_one j

private lemma iterFib_four {m : ℕ} (hm : 3 ≤ m) : iterFib m 4 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  rw [show j + 3 = j + 1 + 1 + 1 by omega, iterFib_inner, iterFib_inner, iterFib_inner]
  exact iterFib_one j

private lemma period_gcd {m k d1 d2 : ℕ} (hd1 : isPeriod m k d1) (hd2 : isPeriod m k d2) :
    isPeriod m k (Nat.gcd d1 d2) := by
  have add_mul : ∀ t, isPeriod m k t → ∀ q x, iterFib m (x + q * t) % k = iterFib m x % k := by
    intro t ht q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      rw [show x + (q + 1) * t = (x + q * t) + t by ring]
      exact (ht _).trans (ih x)
  intro x
  -- Express gcd d1 d2 using Bézout's identity with nonnegative multiples
  have hbez := Nat.gcd_eq_gcd_ab d1 d2
  set a := Nat.gcdA d1 d2
  set b := Nat.gcdB d1 d2
  -- Move negative terms to the other side: x + gcd + n1*d1 + n2*d2 = x + p1*d1 + p2*d2
  let p1 : ℕ := a.toNat
  let n1 : ℕ := (-a).toNat
  let p2 : ℕ := b.toNat
  let n2 : ℕ := (-b).toNat
  have ha : (p1 : ℤ) - (n1 : ℤ) = a := by dsimp [p1, n1]; omega
  have hb : (p2 : ℤ) - (n2 : ℤ) = b := by dsimp [p2, n2]; omega
  have heq : x + Nat.gcd d1 d2 + n1 * d1 + n2 * d2 = x + p1 * d1 + p2 * d2 := by
    have : (Nat.gcd d1 d2 : ℤ) + (n1 : ℤ) * d1 + (n2 : ℤ) * d2 = (p1 : ℤ) * d1 + (p2 : ℤ) * d2 := by
      nlinarith [hbez, ha, hb]
    omega
  have hl : iterFib m (x + Nat.gcd d1 d2 + n1 * d1 + n2 * d2) % k = iterFib m (x + Nat.gcd d1 d2) % k := by
    exact (add_mul d2 hd2 n2 _).trans (add_mul d1 hd1 n1 _)
  have hr : iterFib m (x + p1 * d1 + p2 * d2) % k = iterFib m x % k := by
    exact (add_mul d2 hd2 p2 _).trans (add_mul d1 hd1 p1 _)
  rw [← hl, heq, hr]

private lemma period_mul {m k d q : ℕ} (hd : isPeriod m k d) : isPeriod m k (q * d) := by
  induction q with
  | zero => intro x; simp
  | succ q ih =>
    intro x
    rw [show x + (q + 1) * d = (x + q * d) + d by ring]
    exact (hd _).trans (ih x)

end IterFibPeriodBound

theorem OMA.solution : OMA.R_oeis_a395522_R1.H2 := by
  open IterFibPeriodBound OMA.S_oeis_a395522 OMA.R_oeis_a395522_R1 in
  intro s a c hc0 hcs hchain m d hm hd hper
  have hc_pos : ∀ i ≤ s, 0 < c i := by
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact (hchain i (by omega)).1
  -- SameCoprime6 invariant along the chain
  have hinv : ∀ i ≤ s, SameCoprime6 (iterRank i (c 0)) (c i) := by
    intro i hi
    induction i with
    | zero => intro k _; rfl
    | succ i ih =>
      have hprev := ih (by omega)
      have hbet := pisano_between (hc_pos i (by omega)) (hchain i (by omega)).1
        (hchain i (by omega)).2.1 (hchain i (by omega)).2.2
      have h1 := sameCoprime6_rank (iterRank_pos i (by omega)) (hc_pos i (by omega)) hprev
      intro k hk
      rw [iterRank, h1 k hk]
      constructor
      · intro hd'; exact dvd_trans hd' hbet.1
      · intro hd'
        have hcop4 : Nat.Coprime k 4 :=
          (hk.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right 2
        exact hcop4.dvd_of_dvd_mul_left (dvd_trans hd' hbet.2)
  have hinv_s : SameCoprime6 (iterRank s (c 0)) (24 * 5 ^ a) := hcs ▸ hinv s le_rfl
  -- Part 1: 5^a ∣ iterRank s (c 0), hence 5^a ∣ iterRank m (c 0) ∣ d
  have h5_s : 5 ^ a ∣ iterRank s (c 0) :=
    (hinv_s (5 ^ a) ((by decide : Nat.Coprime 5 6).pow_left a)).mpr (dvd_mul_left _ _)
  have h5_m : ∀ k, 5 ^ a ∣ iterRank (s + k) (c 0) := by
    intro k
    induction k with
    | zero => simpa using h5_s
    | succ k ih =>
      rw [show s + (k + 1) = (s + k) + 1 by omega, iterRank]
      have h := rank_dvd_of_dvd (by positivity : 0 < 5 ^ a) (iterRank_pos (s + k) (by omega)) ih
      rwa [rank_pow_five] at h
  have hrank_dvd_d : iterRank m (c 0) ∣ d := by
    rw [← dvd_iterFib_iff_iterRank_dvd m (by omega)]
    have h0 := hper 0
    rw [zero_add, iterFib_zero, Nat.zero_mod] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  have h5_d : 5 ^ a ∣ d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
    exact dvd_trans (h5_m k) hrank_dvd_d
  -- Part 2: 12 ∣ d
  have h12_d : 12 ∣ d := by
    by_cases h23 : 2 ∣ iterRank s (c 0) ∨ 3 ∣ iterRank s (c 0)
    · -- Case 1: 2 or 3 divides iterRank s (c 0) -> 12 divides iterRank (s + 4) (c 0) ∣ iterRank m (c 0) ∣ d
      have step23 : ∀ n, 0 < n → (2 ∣ n → 3 ∣ rank n) ∧ (3 ∣ n → 4 ∣ rank n) ∧
          (4 ∣ n → 6 ∣ rank n) ∧ (6 ∣ n → 12 ∣ rank n) ∧ (12 ∣ n → 12 ∣ rank n) := by
        intro n hn
        refine ⟨fun h => rank_2 ▸ rank_dvd_of_dvd (by decide) hn h,
          fun h => rank_3 ▸ rank_dvd_of_dvd (by decide) hn h,
          fun h => rank_4 ▸ rank_dvd_of_dvd (by decide) hn h,
          fun h => rank_6 ▸ rank_dvd_of_dvd (by decide) hn h,
          fun h => rank_12 ▸ rank_dvd_of_dvd (by decide) hn h⟩
      have h12_s4 : 12 ∣ iterRank (s + 4) (c 0) := by
        have hp0 : 0 < iterRank s (c 0) := iterRank_pos s (by omega)
        have hp1 : 0 < iterRank (s + 1) (c 0) := iterRank_pos (s + 1) (by omega)
        have hp2 : 0 < iterRank (s + 2) (c 0) := iterRank_pos (s + 2) (by omega)
        have hp3 : 0 < iterRank (s + 3) (c 0) := iterRank_pos (s + 3) (by omega)
        rcases h23 with h2 | h3
        · have h3' : 3 ∣ iterRank (s + 1) (c 0) := (step23 (iterRank s (c 0)) hp0).1 h2
          have h4' : 4 ∣ iterRank (s + 2) (c 0) := (step23 (iterRank (s + 1) (c 0)) hp1).2.1 h3'
          have h6' : 6 ∣ iterRank (s + 3) (c 0) := (step23 (iterRank (s + 2) (c 0)) hp2).2.2.1 h4'
          exact (step23 (iterRank (s + 3) (c 0)) hp3).2.2.2.1 h6'
        · have h4' : 4 ∣ iterRank (s + 1) (c 0) := (step23 (iterRank s (c 0)) hp0).2.1 h3
          have h6' : 6 ∣ iterRank (s + 2) (c 0) := (step23 (iterRank (s + 1) (c 0)) hp1).2.2.1 h4'
          have h12' : 12 ∣ iterRank (s + 3) (c 0) := (step23 (iterRank (s + 2) (c 0)) hp2).2.2.2.1 h6'
          exact (step23 (iterRank (s + 3) (c 0)) hp3).2.2.2.2 h12'
      have h12_ge : ∀ k, 12 ∣ iterRank (s + 4 + k) (c 0) := by
        intro k
        induction k with
        | zero => simpa using h12_s4
        | succ k ih =>
          rw [show s + 4 + (k + 1) = (s + 4 + k) + 1 by omega, iterRank]
          exact (step23 (iterRank (s + 4 + k) (c 0)) (iterRank_pos _ (by omega))).2.2.2.2 ih
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact dvd_trans (h12_ge k) hrank_dvd_d
    · -- Case 2: neither 2 nor 3 divides iterRank s (c 0)
      have ⟨hnd2, hnd3⟩ : ¬ (2 ∣ iterRank s (c 0)) ∧ ¬ (3 ∣ iterRank s (c 0)) :=
        ⟨fun h => h23 (Or.inl h), fun h => h23 (Or.inr h)⟩
      -- Hence iterRank s (c 0) = 5 ^ a, with a ≥ 1, and every iterRank j (c 0) (j ≤ s) is odd
      have hRs_cop6 : Nat.Coprime (iterRank s (c 0)) 6 := by
        have hc2 : Nat.Coprime (iterRank s (c 0)) 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2).symm
        have hc3 : Nat.Coprime (iterRank s (c 0)) 3 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3).symm
        exact hc2.mul_right hc3
      have hRs_eq : iterRank s (c 0) = 5 ^ a := by
        apply Nat.dvd_antisymm
        · have h1 : iterRank s (c 0) ∣ 24 * 5 ^ a := (hinv_s _ hRs_cop6).mp dvd_rfl
          have hc24 : Nat.Coprime (iterRank s (c 0)) 24 := by
            have hc2 := hRs_cop6.coprime_dvd_right (by decide : 2 ∣ 6)
            have hc3 := hRs_cop6.coprime_dvd_right (by decide : 3 ∣ 6)
            rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
            exact (hc2.pow_right 3).mul_right hc3
          exact hc24.dvd_of_dvd_mul_left h1
        · exact h5_s
      have hgt1 : ∀ j, 1 < iterRank j (c 0) := by
        intro j; induction j with
        | zero => exact hc0
        | succ j ih => exact rank_gt_one ih
      have ha_pos : 1 ≤ a := by
        have h1lt := hgt1 s; rw [hRs_eq] at h1lt
        by_contra h
        have ha0 : a = 0 := by omega
        rw [ha0] at h1lt
        norm_num at h1lt
      have hall_odd : ∀ j ≤ s, iterRank j (c 0) % 2 = 1 := by
        intro j hj
        by_contra hev
        have h2j : 2 ∣ iterRank j (c 0) := by omega
        -- If 2 ∣ iterRank j, then 2 or 3 divides iterRank k for all k ≥ j
        have hprop : ∀ t, 2 ∣ iterRank (j + t) (c 0) ∨ 3 ∣ iterRank (j + t) (c 0) := by
          intro t; induction t with
          | zero => left; simpa using h2j
          | succ t ih =>
            rw [show j + (t + 1) = (j + t) + 1 by omega, iterRank]
            rcases ih with h2t | h3t
            · right; exact rank_2 ▸ rank_dvd_of_dvd (by decide) (iterRank_pos _ (by omega)) h2t
            · left; exact dvd_trans (by decide : 2 ∣ 4) (rank_3 ▸ rank_dvd_of_dvd (by decide) (iterRank_pos _ (by omega)) h3t)
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
        rcases ht ▸ hprop t with h2s | h3s
        · exact hnd2 h2s
        · exact hnd3 h3s
      have hc0_ge3 : 3 ≤ c 0 := by
        have := hall_odd 0 (Nat.zero_le s); dsimp [iterRank] at this; omega
      -- Descent lemma: if y % 24 ∈ {1, 13, 17} and y ≡ -1 [ZMOD 5^a], then iterFib s y % c 0 ≠ iterFib s 1 % c 0
      have hdesc : ∀ y : ℕ, (y % 24 = 1 ∨ y % 24 = 13 ∨ y % 24 = 17) →
          (y : ℤ) ≡ -1 [ZMOD (5 ^ a : ℤ)] → iterFib s y % c 0 ≠ iterFib s 1 % c 0 := by
        intro y hy24 hy5
        have hstep : ∀ k ≤ s,
            (iterFib k y % 24 = 1 ∨ iterFib k y % 24 = 13 ∨ iterFib k y % 24 = 17) ∧
            (iterFib k y : ℤ) ≡ -1 [ZMOD (iterRank (s - k) (c 0) : ℤ)] := by
          intro k hk
          induction k with
          | zero =>
            rw [Nat.sub_zero, hRs_eq]
            exact ⟨hy24, hy5⟩
          | succ k ih =>
            obtain ⟨ih24, ihz⟩ := ih (by omega)
            change (Nat.fib (iterFib k y) % 24 = 1 ∨ Nat.fib (iterFib k y) % 24 = 13 ∨
              Nat.fib (iterFib k y) % 24 = 17) ∧
              (Nat.fib (iterFib k y) : ℤ) ≡ -1 [ZMOD (iterRank (s - (k + 1)) (c 0) : ℤ)]
            refine ⟨fib_mod24_closed ih24, ?_⟩
            have hrel : iterRank (s - k) (c 0) = rank (iterRank (s - (k + 1)) (c 0)) := by
              rw [show s - k = (s - (k + 1)) + 1 by omega]; rfl
            rw [hrel] at ihz
            have hodd_r : rank (iterRank (s - (k + 1)) (c 0)) % 2 = 1 := by
              rw [← hrel]; exact hall_odd (s - k) (by omega)
            have hz4 : iterFib k y % 4 = 1 := by omega
            exact fib_neg_one_of_mod (dvd_fib_rank (iterRank_pos _ (by omega))) hodd_r hz4 ihz
        have hfin := (hstep s le_rfl).2
        rw [Nat.sub_self] at hfin
        dsimp [iterRank] at hfin
        rw [iterFib_one]
        intro heq
        have hmod1 : (iterFib s y : ℤ) ≡ (1 : ℤ) [ZMOD (c 0 : ℤ)] :=
          Int.natCast_modEq_iff.mpr heq
        have h2 : (c 0 : ℤ) ∣ 2 := by
          have := Int.modEq_iff_dvd.mp (hfin.symm.trans hmod1)
          simpa using this
        have h2nat : c 0 ∣ 2 := Int.ofNat_dvd.mp h2
        have := Nat.le_of_dvd (by decide) h2nat
        omega
      -- Also 24 * 5^a is a period of iterFib m · % c 0
      have hper245 : isPeriod m (c 0) (24 * 5 ^ a) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
        intro x
        rw [iterFib_add, iterFib_add]
        have hdown := OMA.R_oeis_a395522_R1.descend c s (fun i hi => (hchain i hi).2.1)
        rw [hcs] at hdown
        apply hdown
        exact OMA.R_oeis_a395522_R1.fixed_congr a (rank_24_pow_five a).2 j _ _ (by simp)
      have hper_g : isPeriod m (c 0) (Nat.gcd d (24 * 5 ^ a)) := period_gcd hper hper245
      -- Show 4 ∣ d and 3 ∣ d
      have h4_d : 4 ∣ d := by
        by_contra hnd4
        have hg_dvd : Nat.gcd d (24 * 5 ^ a) ∣ 6 * 5 ^ a := by
          have hg1 : Nat.gcd d (24 * 5 ^ a) ∣ 24 * 5 ^ a := Nat.gcd_dvd_right _ _
          have hg4 : ¬ (4 ∣ Nat.gcd d (24 * 5 ^ a)) := fun h => hnd4 (dvd_trans h (Nat.gcd_dvd_left _ _))
          -- Write gcd as 2^u * q with odd q; since 4 ∤ gcd, u ≤ 1, so gcd ∣ 2 * 3 * 5^a
          obtain ⟨u, v, q, hqpos, hqcop, hgeq⟩ := split_23 (Nat.gcd d (24 * 5 ^ a)) (Nat.gcd_pos_of_pos_left _ hd)
          have hu : u ≤ 1 := by
            by_contra hu2
            have : 4 ∣ Nat.gcd d (24 * 5 ^ a) := by
              rw [hgeq]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (show 4 ∣ 2 ^ u by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)) _) _
            exact hg4 this
          have hv : v ≤ 1 := by
            by_contra hv2
            have h9 : 9 ∣ 24 * 5 ^ a := dvd_trans (by
              rw [hgeq]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 9 ∣ 3 ^ v by
                rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 3 (by omega)) _) _) hg1
            have hcop9 : Nat.Coprime 9 (5 ^ a) := (by decide : Nat.Coprime 9 5).pow_right a
            have : 9 ∣ 24 := hcop9.dvd_of_dvd_mul_right h9
            revert this; decide
          have hq5 : q ∣ 5 ^ a := by
            have hq1 : q ∣ 24 * 5 ^ a := dvd_trans (by rw [hgeq]; exact dvd_mul_left _ _) hg1
            have hcop24 : Nat.Coprime q 24 := by
              rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
              exact ((hqcop.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right 3).mul_right
                (hqcop.coprime_dvd_right (by decide : 3 ∣ 6))
            exact hcop24.dvd_of_dvd_mul_left hq1
          rw [hgeq, show 6 * 5 ^ a = 2 * 3 * 5 ^ a by ring]
          exact mul_dvd_mul (mul_dvd_mul (by simpa using Nat.pow_dvd_pow 2 hu) (by simpa using Nat.pow_dvd_pow 3 hv)) hq5
        obtain ⟨q, hq⟩ := hg_dvd
        have hper6 : isPeriod m (c 0) (6 * 5 ^ a) := by
          rw [hq, mul_comm]; exact period_mul hper_g
        have hEq := hper6 1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
        rw [iterFib_add, iterFib_add, iterFib_one] at hEq
        have horb := orbit_shift_6 k a (by omega)
        exact hdesc _ horb.1 horb.2 hEq
      have h3_d : 3 ∣ d := by
        by_contra hnd3d
        have hg_dvd : Nat.gcd d (24 * 5 ^ a) ∣ 8 * 5 ^ a := by
          have hg1 : Nat.gcd d (24 * 5 ^ a) ∣ 3 * (8 * 5 ^ a) := by
            simpa [show 3 * (8 * 5 ^ a) = 24 * 5 ^ a by ring] using Nat.gcd_dvd_right d (24 * 5 ^ a)
          have hg3 : ¬ (3 ∣ Nat.gcd d (24 * 5 ^ a)) := fun h => hnd3d (dvd_trans h (Nat.gcd_dvd_left _ _))
          have hcop3 : Nat.Coprime (Nat.gcd d (24 * 5 ^ a)) 3 :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hg3).symm
          exact hcop3.dvd_of_dvd_mul_left hg1
        obtain ⟨q, hq⟩ := hg_dvd
        have hper8 : isPeriod m (c 0) (8 * 5 ^ a) := by
          rw [hq, mul_comm]; exact period_mul hper_g
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
        rcases Nat.mod_two_eq_zero_or_one a with heven | hodd_a
        · have hEq := hper8 2
          rw [iterFib_add, iterFib_add, iterFib_two (by omega)] at hEq
          have horb := orbit_shift_8_even k a ha_pos heven (by omega)
          exact hdesc _ horb.1 horb.2 hEq
        · have hEq := hper8 4
          rw [iterFib_add, iterFib_add, iterFib_four (by omega)] at hEq
          have horb := orbit_shift_8_odd k a ha_pos hodd_a (by omega)
          exact hdesc _ horb.1 horb.2 hEq
      exact (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4_d h3_d
  exact ((show Nat.Coprime 12 5 by decide).pow_right a).mul_dvd_of_dvd_of_dvd h12_d h5_d
