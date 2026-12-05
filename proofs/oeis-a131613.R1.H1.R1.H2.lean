import OMAReductions.R_oeis_a131613_R1_H1_R1
import Mathlib
/-! `3^100 ≡ 1 (mod 10^3)` and `3^500 ≡ 1 (mod 10^4)`; a `9` in the explicit tail is a digit of `3^k`. -/
lemma OMA.P89A131613.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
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

lemma OMA.P89A131613.period (P M q r : ℕ) (h : 3 ^ P % M = 1) : 3 ^ (P * q + r) % M = 3 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


lemma OMA.P89A131613.c100_2 (k : ℕ) (h : k % 100 = 2) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 9 := by
    rw [show k = 100 * (k / 100) + 2 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_6 (k : ℕ) (h : k % 100 = 6) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 729 := by
    rw [show k = 100 * (k / 100) + 6 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_10 (k : ℕ) (h : k % 100 = 10) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 49 := by
    rw [show k = 100 * (k / 100) + 10 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_14 (k : ℕ) (h : k % 100 = 14) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 969 := by
    rw [show k = 100 * (k / 100) + 14 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_15 (k : ℕ) (h : k % 100 = 15) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 907 := by
    rw [show k = 100 * (k / 100) + 15 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131613.c100_18 (k : ℕ) (h : k % 100 = 18) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 489 := by
    rw [show k = 100 * (k / 100) + 18 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_22 (k : ℕ) (h : k % 100 = 22) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 609 := by
    rw [show k = 100 * (k / 100) + 22 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_26 (k : ℕ) (h : k % 100 = 26) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 329 := by
    rw [show k = 100 * (k / 100) + 26 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_27 (k : ℕ) (h : k % 100 = 27) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 987 := by
    rw [show k = 100 * (k / 100) + 27 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131613.c100_28 (k : ℕ) (h : k % 100 = 28) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 961 := by
    rw [show k = 100 * (k / 100) + 28 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131613.c100_30 (k : ℕ) (h : k % 100 = 30) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 649 := by
    rw [show k = 100 * (k / 100) + 30 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_31 (k : ℕ) (h : k % 100 = 31) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 947 := by
    rw [show k = 100 * (k / 100) + 31 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131613.c100_34 (k : ℕ) (h : k % 100 = 34) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 569 := by
    rw [show k = 100 * (k / 100) + 34 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_38 (k : ℕ) (h : k % 100 = 38) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 89 := by
    rw [show k = 100 * (k / 100) + 38 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_42 (k : ℕ) (h : k % 100 = 42) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 209 := by
    rw [show k = 100 * (k / 100) + 42 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_46 (k : ℕ) (h : k % 100 = 46) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 929 := by
    rw [show k = 100 * (k / 100) + 46 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_50 (k : ℕ) (h : k % 100 = 50) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 249 := by
    rw [show k = 100 * (k / 100) + 50 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_54 (k : ℕ) (h : k % 100 = 54) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 169 := by
    rw [show k = 100 * (k / 100) + 54 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_58 (k : ℕ) (h : k % 100 = 58) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 689 := by
    rw [show k = 100 * (k / 100) + 58 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_62 (k : ℕ) (h : k % 100 = 62) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 809 := by
    rw [show k = 100 * (k / 100) + 62 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_66 (k : ℕ) (h : k % 100 = 66) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 529 := by
    rw [show k = 100 * (k / 100) + 66 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_70 (k : ℕ) (h : k % 100 = 70) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 849 := by
    rw [show k = 100 * (k / 100) + 70 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_73 (k : ℕ) (h : k % 100 = 73) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 923 := by
    rw [show k = 100 * (k / 100) + 73 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131613.c100_74 (k : ℕ) (h : k % 100 = 74) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 769 := by
    rw [show k = 100 * (k / 100) + 74 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_76 (k : ℕ) (h : k % 100 = 76) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 921 := by
    rw [show k = 100 * (k / 100) + 76 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131613.c100_78 (k : ℕ) (h : k % 100 = 78) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 289 := by
    rw [show k = 100 * (k / 100) + 78 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_82 (k : ℕ) (h : k % 100 = 82) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 409 := by
    rw [show k = 100 * (k / 100) + 82 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_86 (k : ℕ) (h : k % 100 = 86) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 129 := by
    rw [show k = 100 * (k / 100) + 86 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_90 (k : ℕ) (h : k % 100 = 90) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 449 := by
    rw [show k = 100 * (k / 100) + 90 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_94 (k : ℕ) (h : k % 100 = 94) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 369 := by
    rw [show k = 100 * (k / 100) + 94 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c100_97 (k : ℕ) (h : k % 100 = 97) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 963 := by
    rw [show k = 100 * (k / 100) + 97 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131613.c100_98 (k : ℕ) (h : k % 100 = 98) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 889 := by
    rw [show k = 100 * (k / 100) + 98 by omega, OMA.P89A131613.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 0 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 0 = 1 by norm_num, hd] at this

lemma OMA.P89A131613.c500_9 (k : ℕ) (h : k % 500 = 9) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9683 := by
    rw [show k = 500 * (k / 500) + 9 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_25 (k : ℕ) (h : k % 500 = 25) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9443 := by
    rw [show k = 500 * (k / 500) + 25 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_35 (k : ℕ) (h : k % 500 = 35) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9707 := by
    rw [show k = 500 * (k / 500) + 35 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_36 (k : ℕ) (h : k % 500 = 36) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9121 := by
    rw [show k = 500 * (k / 500) + 36 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_61 (k : ℕ) (h : k % 500 = 61) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9603 := by
    rw [show k = 500 * (k / 500) + 61 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_64 (k : ℕ) (h : k % 500 = 64) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9281 := by
    rw [show k = 500 * (k / 500) + 64 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_93 (k : ℕ) (h : k % 500 = 93) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9123 := by
    rw [show k = 500 * (k / 500) + 93 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_121 (k : ℕ) (h : k % 500 = 121) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9203 := by
    rw [show k = 500 * (k / 500) + 121 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_179 (k : ℕ) (h : k % 500 = 179) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9867 := by
    rw [show k = 500 * (k / 500) + 179 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_180 (k : ℕ) (h : k % 500 = 180) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9601 := by
    rw [show k = 500 * (k / 500) + 180 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_183 (k : ℕ) (h : k % 500 = 183) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9227 := by
    rw [show k = 500 * (k / 500) + 183 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_219 (k : ℕ) (h : k % 500 = 219) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9467 := by
    rw [show k = 500 * (k / 500) + 219 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_237 (k : ℕ) (h : k % 500 = 237) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9363 := by
    rw [show k = 500 * (k / 500) + 237 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_259 (k : ℕ) (h : k % 500 = 259) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9067 := by
    rw [show k = 500 * (k / 500) + 259 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_265 (k : ℕ) (h : k % 500 = 265) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9843 := by
    rw [show k = 500 * (k / 500) + 265 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_275 (k : ℕ) (h : k % 500 = 275) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9307 := by
    rw [show k = 500 * (k / 500) + 275 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_284 (k : ℕ) (h : k % 500 = 284) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9681 := by
    rw [show k = 500 * (k / 500) + 284 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_285 (k : ℕ) (h : k % 500 = 285) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9043 := by
    rw [show k = 500 * (k / 500) + 285 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_311 (k : ℕ) (h : k % 500 = 311) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9147 := by
    rw [show k = 500 * (k / 500) + 311 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_343 (k : ℕ) (h : k % 500 = 343) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9627 := by
    rw [show k = 500 * (k / 500) + 343 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_347 (k : ℕ) (h : k % 500 = 347) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9787 := by
    rw [show k = 500 * (k / 500) + 347 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_348 (k : ℕ) (h : k % 500 = 348) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9361 := by
    rw [show k = 500 * (k / 500) + 348 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_360 (k : ℕ) (h : k % 500 = 360) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9201 := by
    rw [show k = 500 * (k / 500) + 360 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_371 (k : ℕ) (h : k % 500 = 371) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9547 := by
    rw [show k = 500 * (k / 500) + 371 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_377 (k : ℕ) (h : k % 500 = 377) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9763 := by
    rw [show k = 500 * (k / 500) + 377 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_392 (k : ℕ) (h : k % 500 = 392) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9041 := by
    rw [show k = 500 * (k / 500) + 392 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_412 (k : ℕ) (h : k % 500 = 412) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9441 := by
    rw [show k = 500 * (k / 500) + 412 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_432 (k : ℕ) (h : k % 500 = 432) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9841 := by
    rw [show k = 500 * (k / 500) + 432 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_433 (k : ℕ) (h : k % 500 = 433) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9523 := by
    rw [show k = 500 * (k / 500) + 433 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_456 (k : ℕ) (h : k % 500 = 456) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9521 := by
    rw [show k = 500 * (k / 500) + 456 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_468 (k : ℕ) (h : k % 500 = 468) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9761 := by
    rw [show k = 500 * (k / 500) + 468 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_469 (k : ℕ) (h : k % 500 = 469) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9283 := by
    rw [show k = 500 * (k / 500) + 469 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131613.c500_487 (k : ℕ) (h : k % 500 = 487) : 9 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 9387 := by
    rw [show k = 500 * (k / 500) + 487 by omega, OMA.P89A131613.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 9 := by omega
  have := OMA.P89A131613.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a131613_R1_H1_R1.H2 := by
  intro k _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A131613.c500_9 k h
  · exact OMA.P89A131613.c500_25 k h
  · exact OMA.P89A131613.c500_35 k h
  · exact OMA.P89A131613.c500_36 k h
  · exact OMA.P89A131613.c500_61 k h
  · exact OMA.P89A131613.c500_64 k h
  · exact OMA.P89A131613.c500_93 k h
  · exact OMA.P89A131613.c500_121 k h
  · exact OMA.P89A131613.c500_179 k h
  · exact OMA.P89A131613.c500_180 k h
  · exact OMA.P89A131613.c500_183 k h
  · exact OMA.P89A131613.c500_219 k h
  · exact OMA.P89A131613.c500_237 k h
  · exact OMA.P89A131613.c500_259 k h
  · exact OMA.P89A131613.c500_265 k h
  · exact OMA.P89A131613.c500_275 k h
  · exact OMA.P89A131613.c500_284 k h
  · exact OMA.P89A131613.c500_285 k h
  · exact OMA.P89A131613.c500_311 k h
  · exact OMA.P89A131613.c500_343 k h
  · exact OMA.P89A131613.c500_347 k h
  · exact OMA.P89A131613.c500_348 k h
  · exact OMA.P89A131613.c500_360 k h
  · exact OMA.P89A131613.c500_371 k h
  · exact OMA.P89A131613.c500_377 k h
  · exact OMA.P89A131613.c500_392 k h
  · exact OMA.P89A131613.c500_412 k h
  · exact OMA.P89A131613.c500_432 k h
  · exact OMA.P89A131613.c500_433 k h
  · exact OMA.P89A131613.c500_456 k h
  · exact OMA.P89A131613.c500_468 k h
  · exact OMA.P89A131613.c500_469 k h
  · exact OMA.P89A131613.c500_487 k h
