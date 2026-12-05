import OMAReductions.R_oeis_a131616_R1_H2_R1
import Mathlib
/-! `3^100 ≡ 1 (mod 10^3)` and `3^500 ≡ 1 (mod 10^4)`; a `6` in the explicit tail is a digit of `3^k`. -/
lemma OMA.P89A131616.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.P89A131616.period (P M q r : ℕ) (h : 3 ^ P % M = 1) : 3 ^ (P * q + r) % M = 3 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


lemma OMA.P89A131616.c100_8 (k : ℕ) (h : k % 100 = 8) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 561 := by
    rw [show k = 100 * (k / 100) + 8 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_9 (k : ℕ) (h : k % 100 = 9) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 683 := by
    rw [show k = 100 * (k / 100) + 9 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_14 (k : ℕ) (h : k % 100 = 14) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 969 := by
    rw [show k = 100 * (k / 100) + 14 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_17 (k : ℕ) (h : k % 100 = 17) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 163 := by
    rw [show k = 100 * (k / 100) + 17 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_19 (k : ℕ) (h : k % 100 = 19) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 467 := by
    rw [show k = 100 * (k / 100) + 19 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_22 (k : ℕ) (h : k % 100 = 22) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 609 := by
    rw [show k = 100 * (k / 100) + 22 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_28 (k : ℕ) (h : k % 100 = 28) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 961 := by
    rw [show k = 100 * (k / 100) + 28 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_30 (k : ℕ) (h : k % 100 = 30) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 649 := by
    rw [show k = 100 * (k / 100) + 30 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_34 (k : ℕ) (h : k % 100 = 34) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 569 := by
    rw [show k = 100 * (k / 100) + 34 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_37 (k : ℕ) (h : k % 100 = 37) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 363 := by
    rw [show k = 100 * (k / 100) + 37 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_39 (k : ℕ) (h : k % 100 = 39) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 267 := by
    rw [show k = 100 * (k / 100) + 39 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_43 (k : ℕ) (h : k % 100 = 43) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 627 := by
    rw [show k = 100 * (k / 100) + 43 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_45 (k : ℕ) (h : k % 100 = 45) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 643 := by
    rw [show k = 100 * (k / 100) + 45 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_48 (k : ℕ) (h : k % 100 = 48) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 361 := by
    rw [show k = 100 * (k / 100) + 48 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_54 (k : ℕ) (h : k % 100 = 54) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 169 := by
    rw [show k = 100 * (k / 100) + 54 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_57 (k : ℕ) (h : k % 100 = 57) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 563 := by
    rw [show k = 100 * (k / 100) + 57 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_58 (k : ℕ) (h : k % 100 = 58) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 689 := by
    rw [show k = 100 * (k / 100) + 58 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_59 (k : ℕ) (h : k % 100 = 59) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 67 := by
    rw [show k = 100 * (k / 100) + 59 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_61 (k : ℕ) (h : k % 100 = 61) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 603 := by
    rw [show k = 100 * (k / 100) + 61 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_68 (k : ℕ) (h : k % 100 = 68) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 761 := by
    rw [show k = 100 * (k / 100) + 68 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_72 (k : ℕ) (h : k % 100 = 72) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 641 := by
    rw [show k = 100 * (k / 100) + 72 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_74 (k : ℕ) (h : k % 100 = 74) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 769 := by
    rw [show k = 100 * (k / 100) + 74 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_77 (k : ℕ) (h : k % 100 = 77) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 763 := by
    rw [show k = 100 * (k / 100) + 77 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_79 (k : ℕ) (h : k % 100 = 79) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 867 := by
    rw [show k = 100 * (k / 100) + 79 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_80 (k : ℕ) (h : k % 100 = 80) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 601 := by
    rw [show k = 100 * (k / 100) + 80 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_84 (k : ℕ) (h : k % 100 = 84) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 681 := by
    rw [show k = 100 * (k / 100) + 84 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131616.c100_88 (k : ℕ) (h : k % 100 = 88) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 161 := by
    rw [show k = 100 * (k / 100) + 88 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_94 (k : ℕ) (h : k % 100 = 94) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 369 := by
    rw [show k = 100 * (k / 100) + 94 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_97 (k : ℕ) (h : k % 100 = 97) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 963 := by
    rw [show k = 100 * (k / 100) + 97 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c100_99 (k : ℕ) (h : k % 100 = 99) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 667 := by
    rw [show k = 100 * (k / 100) + 99 by omega, OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A131616.c500_16 (k : ℕ) (h : k % 500 = 16) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6721 := by
    rw [show k = 500 * (k / 500) + 16 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_24 (k : ℕ) (h : k % 500 = 24) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6481 := by
    rw [show k = 500 * (k / 500) + 24 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_41 (k : ℕ) (h : k % 500 = 41) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6403 := by
    rw [show k = 500 * (k / 500) + 41 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_53 (k : ℕ) (h : k % 500 = 53) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6723 := by
    rw [show k = 500 * (k / 500) + 53 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_63 (k : ℕ) (h : k % 500 = 63) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6427 := by
    rw [show k = 500 * (k / 500) + 63 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_96 (k : ℕ) (h : k % 500 = 96) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6321 := by
    rw [show k = 500 * (k / 500) + 96 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_98 (k : ℕ) (h : k % 500 = 98) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6889 := by
    rw [show k = 500 * (k / 500) + 98 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_101 (k : ℕ) (h : k % 500 = 101) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6003 := by
    rw [show k = 500 * (k / 500) + 101 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_105 (k : ℕ) (h : k % 500 = 105) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6243 := by
    rw [show k = 500 * (k / 500) + 105 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_107 (k : ℕ) (h : k % 500 = 107) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6187 := by
    rw [show k = 500 * (k / 500) + 107 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_120 (k : ℕ) (h : k % 500 = 120) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6401 := by
    rw [show k = 500 * (k / 500) + 120 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_126 (k : ℕ) (h : k % 500 = 126) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6329 := by
    rw [show k = 500 * (k / 500) + 126 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_149 (k : ℕ) (h : k % 500 = 149) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6083 := by
    rw [show k = 500 * (k / 500) + 149 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_162 (k : ℕ) (h : k % 500 = 162) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6809 := by
    rw [show k = 500 * (k / 500) + 162 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_182 (k : ℕ) (h : k % 500 = 182) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6409 := by
    rw [show k = 500 * (k / 500) + 182 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_189 (k : ℕ) (h : k % 500 = 189) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6483 := by
    rw [show k = 500 * (k / 500) + 189 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_195 (k : ℕ) (h : k % 500 = 195) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6107 := by
    rw [show k = 500 * (k / 500) + 195 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_202 (k : ℕ) (h : k % 500 = 202) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6009 := by
    rw [show k = 500 * (k / 500) + 202 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_206 (k : ℕ) (h : k % 500 = 206) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6729 := by
    rw [show k = 500 * (k / 500) + 206 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_213 (k : ℕ) (h : k % 500 = 213) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6323 := by
    rw [show k = 500 * (k / 500) + 213 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_215 (k : ℕ) (h : k % 500 = 215) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6907 := by
    rw [show k = 500 * (k / 500) + 215 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_218 (k : ℕ) (h : k % 500 = 218) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6489 := by
    rw [show k = 500 * (k / 500) + 218 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_223 (k : ℕ) (h : k % 500 = 223) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6827 := by
    rw [show k = 500 * (k / 500) + 223 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_229 (k : ℕ) (h : k % 500 = 229) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6883 := by
    rw [show k = 500 * (k / 500) + 229 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_244 (k : ℕ) (h : k % 500 = 244) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6881 := by
    rw [show k = 500 * (k / 500) + 244 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_250 (k : ℕ) (h : k % 500 = 250) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6249 := by
    rw [show k = 500 * (k / 500) + 250 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_252 (k : ℕ) (h : k % 500 = 252) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6241 := by
    rw [show k = 500 * (k / 500) + 252 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_300 (k : ℕ) (h : k % 500 = 300) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6001 := by
    rw [show k = 500 * (k / 500) + 300 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_304 (k : ℕ) (h : k % 500 = 304) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6081 := by
    rw [show k = 500 * (k / 500) + 304 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_327 (k : ℕ) (h : k % 500 = 327) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6987 := by
    rw [show k = 500 * (k / 500) + 327 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_338 (k : ℕ) (h : k % 500 = 338) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6089 := by
    rw [show k = 500 * (k / 500) + 338 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_391 (k : ℕ) (h : k % 500 = 391) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6347 := by
    rw [show k = 500 * (k / 500) + 391 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_403 (k : ℕ) (h : k % 500 = 403) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6027 := by
    rw [show k = 500 * (k / 500) + 403 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_440 (k : ℕ) (h : k % 500 = 440) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6801 := by
    rw [show k = 500 * (k / 500) + 440 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_451 (k : ℕ) (h : k % 500 = 451) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6747 := by
    rw [show k = 500 * (k / 500) + 451 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_455 (k : ℕ) (h : k % 500 = 455) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6507 := by
    rw [show k = 500 * (k / 500) + 455 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_467 (k : ℕ) (h : k % 500 = 467) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6587 := by
    rw [show k = 500 * (k / 500) + 467 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131616.c500_481 (k : ℕ) (h : k % 500 = 481) : 6 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 6803 := by
    rw [show k = 500 * (k / 500) + 481 by omega, OMA.P89A131616.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 6 := by omega
  have := OMA.P89A131616.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a131616_R1_H2_R1.H2 := by
  intro k _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A131616.c500_16 k h
  · exact OMA.P89A131616.c500_24 k h
  · exact OMA.P89A131616.c500_41 k h
  · exact OMA.P89A131616.c500_53 k h
  · exact OMA.P89A131616.c500_63 k h
  · exact OMA.P89A131616.c500_96 k h
  · exact OMA.P89A131616.c500_98 k h
  · exact OMA.P89A131616.c500_101 k h
  · exact OMA.P89A131616.c500_105 k h
  · exact OMA.P89A131616.c500_107 k h
  · exact OMA.P89A131616.c500_120 k h
  · exact OMA.P89A131616.c500_126 k h
  · exact OMA.P89A131616.c500_149 k h
  · exact OMA.P89A131616.c500_162 k h
  · exact OMA.P89A131616.c500_182 k h
  · exact OMA.P89A131616.c500_189 k h
  · exact OMA.P89A131616.c500_195 k h
  · exact OMA.P89A131616.c500_202 k h
  · exact OMA.P89A131616.c500_206 k h
  · exact OMA.P89A131616.c500_213 k h
  · exact OMA.P89A131616.c500_215 k h
  · exact OMA.P89A131616.c500_218 k h
  · exact OMA.P89A131616.c500_223 k h
  · exact OMA.P89A131616.c500_229 k h
  · exact OMA.P89A131616.c500_244 k h
  · exact OMA.P89A131616.c500_250 k h
  · exact OMA.P89A131616.c500_252 k h
  · exact OMA.P89A131616.c500_300 k h
  · exact OMA.P89A131616.c500_304 k h
  · exact OMA.P89A131616.c500_327 k h
  · exact OMA.P89A131616.c500_338 k h
  · exact OMA.P89A131616.c500_391 k h
  · exact OMA.P89A131616.c500_403 k h
  · exact OMA.P89A131616.c500_440 k h
  · exact OMA.P89A131616.c500_451 k h
  · exact OMA.P89A131616.c500_455 k h
  · exact OMA.P89A131616.c500_467 k h
  · exact OMA.P89A131616.c500_481 k h
