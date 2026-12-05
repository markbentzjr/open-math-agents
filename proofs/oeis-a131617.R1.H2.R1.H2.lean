import OMAReductions.R_oeis_a131617_R1_H2_R1
import Mathlib
/-! `3^100 ≡ 1 (mod 10^3)` and `3^500 ≡ 1 (mod 10^4)`; a `5` in the explicit tail is a digit of `3^k`. -/
lemma OMA.P89A131617.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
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

lemma OMA.P89A131617.period (P M q r : ℕ) (h : 3 ^ P % M = 1) : 3 ^ (P * q + r) % M = 3 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


lemma OMA.P89A131617.c100_8 (k : ℕ) (h : k % 100 = 8) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 561 := by
    rw [show k = 100 * (k / 100) + 8 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_33 (k : ℕ) (h : k % 100 = 33) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 523 := by
    rw [show k = 100 * (k / 100) + 33 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_34 (k : ℕ) (h : k % 100 = 34) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 569 := by
    rw [show k = 100 * (k / 100) + 34 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_55 (k : ℕ) (h : k % 100 = 55) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 507 := by
    rw [show k = 100 * (k / 100) + 55 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_56 (k : ℕ) (h : k % 100 = 56) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 521 := by
    rw [show k = 100 * (k / 100) + 56 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_57 (k : ℕ) (h : k % 100 = 57) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 563 := by
    rw [show k = 100 * (k / 100) + 57 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_66 (k : ℕ) (h : k % 100 = 66) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 529 := by
    rw [show k = 100 * (k / 100) + 66 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_67 (k : ℕ) (h : k % 100 = 67) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 587 := by
    rw [show k = 100 * (k / 100) + 67 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c100_71 (k : ℕ) (h : k % 100 = 71) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 547 := by
    rw [show k = 100 * (k / 100) + 71 by omega, OMA.P89A131617.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A131617.c500_46 (k : ℕ) (h : k % 500 = 46) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5929 := by
    rw [show k = 500 * (k / 500) + 46 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_69 (k : ℕ) (h : k % 500 = 69) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5283 := by
    rw [show k = 500 * (k / 500) + 69 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_70 (k : ℕ) (h : k % 500 = 70) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5849 := by
    rw [show k = 500 * (k / 500) + 70 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_78 (k : ℕ) (h : k % 500 = 78) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5289 := by
    rw [show k = 500 * (k / 500) + 78 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_79 (k : ℕ) (h : k % 500 = 79) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5867 := by
    rw [show k = 500 * (k / 500) + 79 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_83 (k : ℕ) (h : k % 500 = 83) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5227 := by
    rw [show k = 500 * (k / 500) + 83 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_84 (k : ℕ) (h : k % 500 = 84) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5681 := by
    rw [show k = 500 * (k / 500) + 84 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_109 (k : ℕ) (h : k % 500 = 109) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5683 := by
    rw [show k = 500 * (k / 500) + 109 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_119 (k : ℕ) (h : k % 500 = 119) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5467 := by
    rw [show k = 500 * (k / 500) + 119 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_125 (k : ℕ) (h : k % 500 = 125) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5443 := by
    rw [show k = 500 * (k / 500) + 125 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_148 (k : ℕ) (h : k % 500 = 148) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5361 := by
    rw [show k = 500 * (k / 500) + 148 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_159 (k : ℕ) (h : k % 500 = 159) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5067 := by
    rw [show k = 500 * (k / 500) + 159 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_160 (k : ℕ) (h : k % 500 = 160) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5201 := by
    rw [show k = 500 * (k / 500) + 160 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_161 (k : ℕ) (h : k % 500 = 161) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5603 := by
    rw [show k = 500 * (k / 500) + 161 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_175 (k : ℕ) (h : k % 500 = 175) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5307 := by
    rw [show k = 500 * (k / 500) + 175 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_176 (k : ℕ) (h : k % 500 = 176) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5921 := by
    rw [show k = 500 * (k / 500) + 176 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_192 (k : ℕ) (h : k % 500 = 192) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5041 := by
    rw [show k = 500 * (k / 500) + 192 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_193 (k : ℕ) (h : k % 500 = 193) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5123 := by
    rw [show k = 500 * (k / 500) + 193 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_194 (k : ℕ) (h : k % 500 = 194) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5369 := by
    rw [show k = 500 * (k / 500) + 194 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_210 (k : ℕ) (h : k % 500 = 210) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5049 := by
    rw [show k = 500 * (k / 500) + 210 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_211 (k : ℕ) (h : k % 500 = 211) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5147 := by
    rw [show k = 500 * (k / 500) + 211 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_212 (k : ℕ) (h : k % 500 = 212) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5441 := by
    rw [show k = 500 * (k / 500) + 212 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_221 (k : ℕ) (h : k % 500 = 221) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5203 := by
    rw [show k = 500 * (k / 500) + 221 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_222 (k : ℕ) (h : k % 500 = 222) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5609 := by
    rw [show k = 500 * (k / 500) + 222 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_232 (k : ℕ) (h : k % 500 = 232) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5841 := by
    rw [show k = 500 * (k / 500) + 232 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_242 (k : ℕ) (h : k % 500 = 242) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5209 := by
    rw [show k = 500 * (k / 500) + 242 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_243 (k : ℕ) (h : k % 500 = 243) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5627 := by
    rw [show k = 500 * (k / 500) + 243 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_247 (k : ℕ) (h : k % 500 = 247) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5787 := by
    rw [show k = 500 * (k / 500) + 247 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_268 (k : ℕ) (h : k % 500 = 268) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5761 := by
    rw [show k = 500 * (k / 500) + 268 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_331 (k : ℕ) (h : k % 500 = 331) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5947 := by
    rw [show k = 500 * (k / 500) + 331 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_336 (k : ℕ) (h : k % 500 = 336) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5121 := by
    rw [show k = 500 * (k / 500) + 336 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_337 (k : ℕ) (h : k % 500 = 337) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5363 := by
    rw [show k = 500 * (k / 500) + 337 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_364 (k : ℕ) (h : k % 500 = 364) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5281 := by
    rw [show k = 500 * (k / 500) + 364 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_365 (k : ℕ) (h : k % 500 = 365) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5843 := by
    rw [show k = 500 * (k / 500) + 365 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_373 (k : ℕ) (h : k % 500 = 373) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5923 := by
    rw [show k = 500 * (k / 500) + 373 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_385 (k : ℕ) (h : k % 500 = 385) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5043 := by
    rw [show k = 500 * (k / 500) + 385 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_386 (k : ℕ) (h : k % 500 = 386) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5129 := by
    rw [show k = 500 * (k / 500) + 386 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_387 (k : ℕ) (h : k % 500 = 387) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5387 := by
    rw [show k = 500 * (k / 500) + 387 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_390 (k : ℕ) (h : k % 500 = 390) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5449 := by
    rw [show k = 500 * (k / 500) + 390 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_435 (k : ℕ) (h : k % 500 = 435) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5707 := by
    rw [show k = 500 * (k / 500) + 435 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_458 (k : ℕ) (h : k % 500 = 458) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5689 := by
    rw [show k = 500 * (k / 500) + 458 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_474 (k : ℕ) (h : k % 500 = 474) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5769 := by
    rw [show k = 500 * (k / 500) + 474 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_477 (k : ℕ) (h : k % 500 = 477) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5763 := by
    rw [show k = 500 * (k / 500) + 477 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A131617.c500_480 (k : ℕ) (h : k % 500 = 480) : 5 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 5601 := by
    rw [show k = 500 * (k / 500) + 480 by omega, OMA.P89A131617.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 5 := by omega
  have := OMA.P89A131617.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a131617_R1_H2_R1.H2 := by
  intro k _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A131617.c500_46 k h
  · exact OMA.P89A131617.c500_69 k h
  · exact OMA.P89A131617.c500_70 k h
  · exact OMA.P89A131617.c500_78 k h
  · exact OMA.P89A131617.c500_79 k h
  · exact OMA.P89A131617.c500_83 k h
  · exact OMA.P89A131617.c500_84 k h
  · exact OMA.P89A131617.c500_109 k h
  · exact OMA.P89A131617.c500_119 k h
  · exact OMA.P89A131617.c500_125 k h
  · exact OMA.P89A131617.c500_148 k h
  · exact OMA.P89A131617.c500_159 k h
  · exact OMA.P89A131617.c500_160 k h
  · exact OMA.P89A131617.c500_161 k h
  · exact OMA.P89A131617.c500_175 k h
  · exact OMA.P89A131617.c500_176 k h
  · exact OMA.P89A131617.c500_192 k h
  · exact OMA.P89A131617.c500_193 k h
  · exact OMA.P89A131617.c500_194 k h
  · exact OMA.P89A131617.c500_210 k h
  · exact OMA.P89A131617.c500_211 k h
  · exact OMA.P89A131617.c500_212 k h
  · exact OMA.P89A131617.c500_221 k h
  · exact OMA.P89A131617.c500_222 k h
  · exact OMA.P89A131617.c500_232 k h
  · exact OMA.P89A131617.c500_242 k h
  · exact OMA.P89A131617.c500_243 k h
  · exact OMA.P89A131617.c500_247 k h
  · exact OMA.P89A131617.c500_268 k h
  · exact OMA.P89A131617.c500_331 k h
  · exact OMA.P89A131617.c500_336 k h
  · exact OMA.P89A131617.c500_337 k h
  · exact OMA.P89A131617.c500_364 k h
  · exact OMA.P89A131617.c500_365 k h
  · exact OMA.P89A131617.c500_373 k h
  · exact OMA.P89A131617.c500_385 k h
  · exact OMA.P89A131617.c500_386 k h
  · exact OMA.P89A131617.c500_387 k h
  · exact OMA.P89A131617.c500_390 k h
  · exact OMA.P89A131617.c500_435 k h
  · exact OMA.P89A131617.c500_458 k h
  · exact OMA.P89A131617.c500_474 k h
  · exact OMA.P89A131617.c500_477 k h
  · exact OMA.P89A131617.c500_480 k h
