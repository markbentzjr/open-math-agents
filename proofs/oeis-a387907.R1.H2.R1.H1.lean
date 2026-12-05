import OMAReductions.R_oeis_a387907_R1_H2_R1
import Mathlib
/-! The last six digits of `2^n` are periodic in `n ≥ 6` with period `12500`; for each class the
explicit tail `2^r mod 10^6` has an odd digit, which is a digit of `2^n`. -/
lemma OMA.A387907.step (m : ℕ) (hm : 6 ≤ m) : 2 ^ (m + 12500) % 1000000 = 2 ^ m % 1000000 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
  have h : 2 ^ 12506 % 1000000 = 64 := by decide +kernel
  rw [show t + 6 + 12500 = t + 12506 by omega, pow_add, Nat.mul_mod, h, pow_add, Nat.mul_mod]
  norm_num

lemma OMA.A387907.period (q r : ℕ) (hr : 6 ≤ r) : 2 ^ (12500 * q + r) % 1000000 = 2 ^ r % 1000000 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 12500 * (q + 1) + r = (12500 * q + r) + 12500 by ring, OMA.A387907.step _ (by omega), ih]

lemma OMA.A387907.digit (i : ℕ) : ∀ x : ℕ, Odd (x / 10 ^ i % 10) → ∃ d ∈ Nat.digits 10 x, Odd d := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    exact ⟨x % 10, by rw [Nat.digits_def' (by norm_num) hx0]; exact List.mem_cons_self .., hx⟩
  | succ i ih =>
    intro x hx
    have hx' : Odd (x / 10 / 10 ^ i % 10) := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    obtain ⟨d, hd, hod⟩ := ih (x / 10) hx'
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hd
      · exact h
    exact ⟨d, by rw [Nat.digits_def' (by norm_num) hx0]; exact List.mem_cons_of_mem _ hd, hod⟩


lemma OMA.A387907.c_223 (n : ℕ) (h : n % 12500 = 223) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 124608 := by
    rw [show n = 12500 * (n / 12500) + 223 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_326 (n : ℕ) (h : n % 12500 = 326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 940864 := by
    rw [show n = 12500 * (n / 12500) + 326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_343 (n : ℕ) (h : n % 12500 = 343) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 926208 := by
    rw [show n = 12500 * (n / 12500) + 343 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_399 (n : ℕ) (h : n % 12500 = 399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 746688 := by
    rw [show n = 12500 * (n / 12500) + 399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_466 (n : ℕ) (h : n % 12500 = 466) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 382464 := by
    rw [show n = 12500 * (n / 12500) + 466 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_490 (n : ℕ) (h : n % 12500 = 490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 140224 := by
    rw [show n = 12500 * (n / 12500) + 490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_723 (n : ℕ) (h : n % 12500 = 723) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 964608 := by
    rw [show n = 12500 * (n / 12500) + 723 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_791 (n : ℕ) (h : n % 12500 = 791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 304448 := by
    rw [show n = 12500 * (n / 12500) + 791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_819 (n : ℕ) (h : n % 12500 = 819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 708288 := by
    rw [show n = 12500 * (n / 12500) + 819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_843 (n : ℕ) (h : n % 12500 = 843) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 766208 := by
    rw [show n = 12500 * (n / 12500) + 843 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_899 (n : ℕ) (h : n % 12500 = 899) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 986688 := by
    rw [show n = 12500 * (n / 12500) + 899 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_923 (n : ℕ) (h : n % 12500 = 923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 700608 := by
    rw [show n = 12500 * (n / 12500) + 923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_966 (n : ℕ) (h : n % 12500 = 966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 102464 := by
    rw [show n = 12500 * (n / 12500) + 966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_991 (n : ℕ) (h : n % 12500 = 991) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 320448 := by
    rw [show n = 12500 * (n / 12500) + 991 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1206 (n : ℕ) (h : n % 12500 = 1206) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 728064 := by
    rw [show n = 12500 * (n / 12500) + 1206 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_1219 (n : ℕ) (h : n % 12500 = 1219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 300288 := by
    rw [show n = 12500 * (n / 12500) + 1219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1271 (n : ℕ) (h : n % 12500 = 1271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 502848 := by
    rw [show n = 12500 * (n / 12500) + 1271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_1291 (n : ℕ) (h : n % 12500 = 1291) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 344448 := by
    rw [show n = 12500 * (n / 12500) + 1291 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1311 (n : ℕ) (h : n % 12500 = 1311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 906048 := by
    rw [show n = 12500 * (n / 12500) + 1311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_1319 (n : ℕ) (h : n % 12500 = 1319) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 948288 := by
    rw [show n = 12500 * (n / 12500) + 1319 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_1326 (n : ℕ) (h : n % 12500 = 1326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 380864 := by
    rw [show n = 12500 * (n / 12500) + 1326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1423 (n : ℕ) (h : n % 12500 = 1423) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 540608 := by
    rw [show n = 12500 * (n / 12500) + 1423 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_1426 (n : ℕ) (h : n % 12500 = 1426) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 324864 := by
    rw [show n = 12500 * (n / 12500) + 1426 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1490 (n : ℕ) (h : n % 12500 = 1490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 180224 := by
    rw [show n = 12500 * (n / 12500) + 1490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_1491 (n : ℕ) (h : n % 12500 = 1491) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 360448 := by
    rw [show n = 12500 * (n / 12500) + 1491 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1719 (n : ℕ) (h : n % 12500 = 1719) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 540288 := by
    rw [show n = 12500 * (n / 12500) + 1719 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_1771 (n : ℕ) (h : n % 12500 = 1771) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 542848 := by
    rw [show n = 12500 * (n / 12500) + 1771 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_1791 (n : ℕ) (h : n % 12500 = 1791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 384448 := by
    rw [show n = 12500 * (n / 12500) + 1791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1811 (n : ℕ) (h : n % 12500 = 1811) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 946048 := by
    rw [show n = 12500 * (n / 12500) + 1811 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_1819 (n : ℕ) (h : n % 12500 = 1819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 188288 := by
    rw [show n = 12500 * (n / 12500) + 1819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_1826 (n : ℕ) (h : n % 12500 = 1826) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 100864 := by
    rw [show n = 12500 * (n / 12500) + 1826 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_1923 (n : ℕ) (h : n % 12500 = 1923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 380608 := by
    rw [show n = 12500 * (n / 12500) + 1923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_1966 (n : ℕ) (h : n % 12500 = 1966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 542464 := by
    rw [show n = 12500 * (n / 12500) + 1966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_1990 (n : ℕ) (h : n % 12500 = 1990) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 700224 := by
    rw [show n = 12500 * (n / 12500) + 1990 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_2206 (n : ℕ) (h : n % 12500 = 2206) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 168064 := by
    rw [show n = 12500 * (n / 12500) + 2206 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_2219 (n : ℕ) (h : n % 12500 = 2219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 780288 := by
    rw [show n = 12500 * (n / 12500) + 2219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_2271 (n : ℕ) (h : n % 12500 = 2271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 582848 := by
    rw [show n = 12500 * (n / 12500) + 2271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_2311 (n : ℕ) (h : n % 12500 = 2311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 986048 := by
    rw [show n = 12500 * (n / 12500) + 2311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_2399 (n : ℕ) (h : n % 12500 = 2399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 706688 := by
    rw [show n = 12500 * (n / 12500) + 2399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_2426 (n : ℕ) (h : n % 12500 = 2426) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 764864 := by
    rw [show n = 12500 * (n / 12500) + 2426 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_2723 (n : ℕ) (h : n % 12500 = 2723) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 324608 := by
    rw [show n = 12500 * (n / 12500) + 2723 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_2826 (n : ℕ) (h : n % 12500 = 2826) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 540864 := by
    rw [show n = 12500 * (n / 12500) + 2826 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_2843 (n : ℕ) (h : n % 12500 = 2843) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 126208 := by
    rw [show n = 12500 * (n / 12500) + 2843 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_2899 (n : ℕ) (h : n % 12500 = 2899) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 946688 := by
    rw [show n = 12500 * (n / 12500) + 2899 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_2966 (n : ℕ) (h : n % 12500 = 2966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 982464 := by
    rw [show n = 12500 * (n / 12500) + 2966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_2990 (n : ℕ) (h : n % 12500 = 2990) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 740224 := by
    rw [show n = 12500 * (n / 12500) + 2990 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_3223 (n : ℕ) (h : n % 12500 = 3223) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 164608 := by
    rw [show n = 12500 * (n / 12500) + 3223 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_3291 (n : ℕ) (h : n % 12500 = 3291) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 504448 := by
    rw [show n = 12500 * (n / 12500) + 3291 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_3319 (n : ℕ) (h : n % 12500 = 3319) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 908288 := by
    rw [show n = 12500 * (n / 12500) + 3319 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_3343 (n : ℕ) (h : n % 12500 = 3343) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 966208 := by
    rw [show n = 12500 * (n / 12500) + 3343 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_3399 (n : ℕ) (h : n % 12500 = 3399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 186688 := by
    rw [show n = 12500 * (n / 12500) + 3399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_3423 (n : ℕ) (h : n % 12500 = 3423) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 900608 := by
    rw [show n = 12500 * (n / 12500) + 3423 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_3466 (n : ℕ) (h : n % 12500 = 3466) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 702464 := by
    rw [show n = 12500 * (n / 12500) + 3466 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_3491 (n : ℕ) (h : n % 12500 = 3491) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 520448 := by
    rw [show n = 12500 * (n / 12500) + 3491 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_3706 (n : ℕ) (h : n % 12500 = 3706) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 328064 := by
    rw [show n = 12500 * (n / 12500) + 3706 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_3719 (n : ℕ) (h : n % 12500 = 3719) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 500288 := by
    rw [show n = 12500 * (n / 12500) + 3719 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_3771 (n : ℕ) (h : n % 12500 = 3771) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 702848 := by
    rw [show n = 12500 * (n / 12500) + 3771 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_3791 (n : ℕ) (h : n % 12500 = 3791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 544448 := by
    rw [show n = 12500 * (n / 12500) + 3791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_3811 (n : ℕ) (h : n % 12500 = 3811) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 106048 := by
    rw [show n = 12500 * (n / 12500) + 3811 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_3819 (n : ℕ) (h : n % 12500 = 3819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 148288 := by
    rw [show n = 12500 * (n / 12500) + 3819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_3826 (n : ℕ) (h : n % 12500 = 3826) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 980864 := by
    rw [show n = 12500 * (n / 12500) + 3826 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_3923 (n : ℕ) (h : n % 12500 = 3923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 740608 := by
    rw [show n = 12500 * (n / 12500) + 3923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_3926 (n : ℕ) (h : n % 12500 = 3926) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 924864 := by
    rw [show n = 12500 * (n / 12500) + 3926 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_3990 (n : ℕ) (h : n % 12500 = 3990) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 780224 := by
    rw [show n = 12500 * (n / 12500) + 3990 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_3991 (n : ℕ) (h : n % 12500 = 3991) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 560448 := by
    rw [show n = 12500 * (n / 12500) + 3991 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_4219 (n : ℕ) (h : n % 12500 = 4219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 740288 := by
    rw [show n = 12500 * (n / 12500) + 4219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_4271 (n : ℕ) (h : n % 12500 = 4271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 742848 := by
    rw [show n = 12500 * (n / 12500) + 4271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_4291 (n : ℕ) (h : n % 12500 = 4291) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 584448 := by
    rw [show n = 12500 * (n / 12500) + 4291 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_4311 (n : ℕ) (h : n % 12500 = 4311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 146048 := by
    rw [show n = 12500 * (n / 12500) + 4311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_4319 (n : ℕ) (h : n % 12500 = 4319) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 388288 := by
    rw [show n = 12500 * (n / 12500) + 4319 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_4326 (n : ℕ) (h : n % 12500 = 4326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 700864 := by
    rw [show n = 12500 * (n / 12500) + 4326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_4423 (n : ℕ) (h : n % 12500 = 4423) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 580608 := by
    rw [show n = 12500 * (n / 12500) + 4423 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_4466 (n : ℕ) (h : n % 12500 = 4466) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 142464 := by
    rw [show n = 12500 * (n / 12500) + 4466 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_4490 (n : ℕ) (h : n % 12500 = 4490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 300224 := by
    rw [show n = 12500 * (n / 12500) + 4490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_4706 (n : ℕ) (h : n % 12500 = 4706) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 768064 := by
    rw [show n = 12500 * (n / 12500) + 4706 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_4719 (n : ℕ) (h : n % 12500 = 4719) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 980288 := by
    rw [show n = 12500 * (n / 12500) + 4719 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_4771 (n : ℕ) (h : n % 12500 = 4771) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 782848 := by
    rw [show n = 12500 * (n / 12500) + 4771 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_4811 (n : ℕ) (h : n % 12500 = 4811) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 186048 := by
    rw [show n = 12500 * (n / 12500) + 4811 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_4899 (n : ℕ) (h : n % 12500 = 4899) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 906688 := by
    rw [show n = 12500 * (n / 12500) + 4899 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_4926 (n : ℕ) (h : n % 12500 = 4926) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 364864 := by
    rw [show n = 12500 * (n / 12500) + 4926 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_5223 (n : ℕ) (h : n % 12500 = 5223) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 524608 := by
    rw [show n = 12500 * (n / 12500) + 5223 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_5326 (n : ℕ) (h : n % 12500 = 5326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 140864 := by
    rw [show n = 12500 * (n / 12500) + 5326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_5343 (n : ℕ) (h : n % 12500 = 5343) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 326208 := by
    rw [show n = 12500 * (n / 12500) + 5343 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_5399 (n : ℕ) (h : n % 12500 = 5399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 146688 := by
    rw [show n = 12500 * (n / 12500) + 5399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_5466 (n : ℕ) (h : n % 12500 = 5466) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 582464 := by
    rw [show n = 12500 * (n / 12500) + 5466 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_5490 (n : ℕ) (h : n % 12500 = 5490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 340224 := by
    rw [show n = 12500 * (n / 12500) + 5490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_5723 (n : ℕ) (h : n % 12500 = 5723) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 364608 := by
    rw [show n = 12500 * (n / 12500) + 5723 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_5791 (n : ℕ) (h : n % 12500 = 5791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 704448 := by
    rw [show n = 12500 * (n / 12500) + 5791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_5819 (n : ℕ) (h : n % 12500 = 5819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 108288 := by
    rw [show n = 12500 * (n / 12500) + 5819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_5843 (n : ℕ) (h : n % 12500 = 5843) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 166208 := by
    rw [show n = 12500 * (n / 12500) + 5843 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_5899 (n : ℕ) (h : n % 12500 = 5899) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 386688 := by
    rw [show n = 12500 * (n / 12500) + 5899 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_5923 (n : ℕ) (h : n % 12500 = 5923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 100608 := by
    rw [show n = 12500 * (n / 12500) + 5923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_5966 (n : ℕ) (h : n % 12500 = 5966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 302464 := by
    rw [show n = 12500 * (n / 12500) + 5966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_5991 (n : ℕ) (h : n % 12500 = 5991) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 720448 := by
    rw [show n = 12500 * (n / 12500) + 5991 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_6206 (n : ℕ) (h : n % 12500 = 6206) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 928064 := by
    rw [show n = 12500 * (n / 12500) + 6206 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_6219 (n : ℕ) (h : n % 12500 = 6219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 700288 := by
    rw [show n = 12500 * (n / 12500) + 6219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_6271 (n : ℕ) (h : n % 12500 = 6271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 902848 := by
    rw [show n = 12500 * (n / 12500) + 6271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_6291 (n : ℕ) (h : n % 12500 = 6291) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 744448 := by
    rw [show n = 12500 * (n / 12500) + 6291 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_6311 (n : ℕ) (h : n % 12500 = 6311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 306048 := by
    rw [show n = 12500 * (n / 12500) + 6311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_6319 (n : ℕ) (h : n % 12500 = 6319) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 348288 := by
    rw [show n = 12500 * (n / 12500) + 6319 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_6326 (n : ℕ) (h : n % 12500 = 6326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 580864 := by
    rw [show n = 12500 * (n / 12500) + 6326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_6423 (n : ℕ) (h : n % 12500 = 6423) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 940608 := by
    rw [show n = 12500 * (n / 12500) + 6423 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_6426 (n : ℕ) (h : n % 12500 = 6426) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 524864 := by
    rw [show n = 12500 * (n / 12500) + 6426 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_6490 (n : ℕ) (h : n % 12500 = 6490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 380224 := by
    rw [show n = 12500 * (n / 12500) + 6490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_6491 (n : ℕ) (h : n % 12500 = 6491) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 760448 := by
    rw [show n = 12500 * (n / 12500) + 6491 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_6719 (n : ℕ) (h : n % 12500 = 6719) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 940288 := by
    rw [show n = 12500 * (n / 12500) + 6719 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_6771 (n : ℕ) (h : n % 12500 = 6771) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 942848 := by
    rw [show n = 12500 * (n / 12500) + 6771 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_6791 (n : ℕ) (h : n % 12500 = 6791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 784448 := by
    rw [show n = 12500 * (n / 12500) + 6791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_6811 (n : ℕ) (h : n % 12500 = 6811) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 346048 := by
    rw [show n = 12500 * (n / 12500) + 6811 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_6819 (n : ℕ) (h : n % 12500 = 6819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 588288 := by
    rw [show n = 12500 * (n / 12500) + 6819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_6826 (n : ℕ) (h : n % 12500 = 6826) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 300864 := by
    rw [show n = 12500 * (n / 12500) + 6826 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_6923 (n : ℕ) (h : n % 12500 = 6923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 780608 := by
    rw [show n = 12500 * (n / 12500) + 6923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_6966 (n : ℕ) (h : n % 12500 = 6966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 742464 := by
    rw [show n = 12500 * (n / 12500) + 6966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_6990 (n : ℕ) (h : n % 12500 = 6990) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 900224 := by
    rw [show n = 12500 * (n / 12500) + 6990 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_7206 (n : ℕ) (h : n % 12500 = 7206) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 368064 := by
    rw [show n = 12500 * (n / 12500) + 7206 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_7219 (n : ℕ) (h : n % 12500 = 7219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 180288 := by
    rw [show n = 12500 * (n / 12500) + 7219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_7271 (n : ℕ) (h : n % 12500 = 7271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 982848 := by
    rw [show n = 12500 * (n / 12500) + 7271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_7311 (n : ℕ) (h : n % 12500 = 7311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 386048 := by
    rw [show n = 12500 * (n / 12500) + 7311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_7399 (n : ℕ) (h : n % 12500 = 7399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 106688 := by
    rw [show n = 12500 * (n / 12500) + 7399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_7426 (n : ℕ) (h : n % 12500 = 7426) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 964864 := by
    rw [show n = 12500 * (n / 12500) + 7426 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_7723 (n : ℕ) (h : n % 12500 = 7723) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 724608 := by
    rw [show n = 12500 * (n / 12500) + 7723 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_7826 (n : ℕ) (h : n % 12500 = 7826) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 740864 := by
    rw [show n = 12500 * (n / 12500) + 7826 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_7843 (n : ℕ) (h : n % 12500 = 7843) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 526208 := by
    rw [show n = 12500 * (n / 12500) + 7843 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_7899 (n : ℕ) (h : n % 12500 = 7899) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 346688 := by
    rw [show n = 12500 * (n / 12500) + 7899 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_7966 (n : ℕ) (h : n % 12500 = 7966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 182464 := by
    rw [show n = 12500 * (n / 12500) + 7966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_7990 (n : ℕ) (h : n % 12500 = 7990) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 940224 := by
    rw [show n = 12500 * (n / 12500) + 7990 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_8223 (n : ℕ) (h : n % 12500 = 8223) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 564608 := by
    rw [show n = 12500 * (n / 12500) + 8223 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_8291 (n : ℕ) (h : n % 12500 = 8291) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 904448 := by
    rw [show n = 12500 * (n / 12500) + 8291 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_8319 (n : ℕ) (h : n % 12500 = 8319) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 308288 := by
    rw [show n = 12500 * (n / 12500) + 8319 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_8343 (n : ℕ) (h : n % 12500 = 8343) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 366208 := by
    rw [show n = 12500 * (n / 12500) + 8343 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_8399 (n : ℕ) (h : n % 12500 = 8399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 586688 := by
    rw [show n = 12500 * (n / 12500) + 8399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_8423 (n : ℕ) (h : n % 12500 = 8423) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 300608 := by
    rw [show n = 12500 * (n / 12500) + 8423 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_8466 (n : ℕ) (h : n % 12500 = 8466) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 902464 := by
    rw [show n = 12500 * (n / 12500) + 8466 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_8491 (n : ℕ) (h : n % 12500 = 8491) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 920448 := by
    rw [show n = 12500 * (n / 12500) + 8491 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_8706 (n : ℕ) (h : n % 12500 = 8706) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 528064 := by
    rw [show n = 12500 * (n / 12500) + 8706 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_8719 (n : ℕ) (h : n % 12500 = 8719) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 900288 := by
    rw [show n = 12500 * (n / 12500) + 8719 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_8771 (n : ℕ) (h : n % 12500 = 8771) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 102848 := by
    rw [show n = 12500 * (n / 12500) + 8771 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_8791 (n : ℕ) (h : n % 12500 = 8791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 944448 := by
    rw [show n = 12500 * (n / 12500) + 8791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_8811 (n : ℕ) (h : n % 12500 = 8811) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 506048 := by
    rw [show n = 12500 * (n / 12500) + 8811 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_8819 (n : ℕ) (h : n % 12500 = 8819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 548288 := by
    rw [show n = 12500 * (n / 12500) + 8819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_8826 (n : ℕ) (h : n % 12500 = 8826) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 180864 := by
    rw [show n = 12500 * (n / 12500) + 8826 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_8923 (n : ℕ) (h : n % 12500 = 8923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 140608 := by
    rw [show n = 12500 * (n / 12500) + 8923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_8926 (n : ℕ) (h : n % 12500 = 8926) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 124864 := by
    rw [show n = 12500 * (n / 12500) + 8926 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_8990 (n : ℕ) (h : n % 12500 = 8990) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 980224 := by
    rw [show n = 12500 * (n / 12500) + 8990 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_8991 (n : ℕ) (h : n % 12500 = 8991) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 960448 := by
    rw [show n = 12500 * (n / 12500) + 8991 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_9219 (n : ℕ) (h : n % 12500 = 9219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 140288 := by
    rw [show n = 12500 * (n / 12500) + 9219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_9271 (n : ℕ) (h : n % 12500 = 9271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 142848 := by
    rw [show n = 12500 * (n / 12500) + 9271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_9291 (n : ℕ) (h : n % 12500 = 9291) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 984448 := by
    rw [show n = 12500 * (n / 12500) + 9291 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_9311 (n : ℕ) (h : n % 12500 = 9311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 546048 := by
    rw [show n = 12500 * (n / 12500) + 9311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_9319 (n : ℕ) (h : n % 12500 = 9319) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 788288 := by
    rw [show n = 12500 * (n / 12500) + 9319 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_9326 (n : ℕ) (h : n % 12500 = 9326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 900864 := by
    rw [show n = 12500 * (n / 12500) + 9326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_9423 (n : ℕ) (h : n % 12500 = 9423) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 980608 := by
    rw [show n = 12500 * (n / 12500) + 9423 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_9466 (n : ℕ) (h : n % 12500 = 9466) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 342464 := by
    rw [show n = 12500 * (n / 12500) + 9466 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_9490 (n : ℕ) (h : n % 12500 = 9490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 500224 := by
    rw [show n = 12500 * (n / 12500) + 9490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_9706 (n : ℕ) (h : n % 12500 = 9706) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 968064 := by
    rw [show n = 12500 * (n / 12500) + 9706 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_9719 (n : ℕ) (h : n % 12500 = 9719) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 380288 := by
    rw [show n = 12500 * (n / 12500) + 9719 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_9771 (n : ℕ) (h : n % 12500 = 9771) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 182848 := by
    rw [show n = 12500 * (n / 12500) + 9771 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_9811 (n : ℕ) (h : n % 12500 = 9811) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 586048 := by
    rw [show n = 12500 * (n / 12500) + 9811 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_9899 (n : ℕ) (h : n % 12500 = 9899) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 306688 := by
    rw [show n = 12500 * (n / 12500) + 9899 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_9926 (n : ℕ) (h : n % 12500 = 9926) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 564864 := by
    rw [show n = 12500 * (n / 12500) + 9926 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_10223 (n : ℕ) (h : n % 12500 = 10223) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 924608 := by
    rw [show n = 12500 * (n / 12500) + 10223 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_10326 (n : ℕ) (h : n % 12500 = 10326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 340864 := by
    rw [show n = 12500 * (n / 12500) + 10326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_10343 (n : ℕ) (h : n % 12500 = 10343) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 726208 := by
    rw [show n = 12500 * (n / 12500) + 10343 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_10399 (n : ℕ) (h : n % 12500 = 10399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 546688 := by
    rw [show n = 12500 * (n / 12500) + 10399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_10466 (n : ℕ) (h : n % 12500 = 10466) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 782464 := by
    rw [show n = 12500 * (n / 12500) + 10466 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_10490 (n : ℕ) (h : n % 12500 = 10490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 540224 := by
    rw [show n = 12500 * (n / 12500) + 10490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_10723 (n : ℕ) (h : n % 12500 = 10723) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 764608 := by
    rw [show n = 12500 * (n / 12500) + 10723 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_10791 (n : ℕ) (h : n % 12500 = 10791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 104448 := by
    rw [show n = 12500 * (n / 12500) + 10791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_10819 (n : ℕ) (h : n % 12500 = 10819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 508288 := by
    rw [show n = 12500 * (n / 12500) + 10819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_10843 (n : ℕ) (h : n % 12500 = 10843) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 566208 := by
    rw [show n = 12500 * (n / 12500) + 10843 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_10899 (n : ℕ) (h : n % 12500 = 10899) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 786688 := by
    rw [show n = 12500 * (n / 12500) + 10899 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_10923 (n : ℕ) (h : n % 12500 = 10923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 500608 := by
    rw [show n = 12500 * (n / 12500) + 10923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_10966 (n : ℕ) (h : n % 12500 = 10966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 502464 := by
    rw [show n = 12500 * (n / 12500) + 10966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_10991 (n : ℕ) (h : n % 12500 = 10991) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 120448 := by
    rw [show n = 12500 * (n / 12500) + 10991 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_11206 (n : ℕ) (h : n % 12500 = 11206) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 128064 := by
    rw [show n = 12500 * (n / 12500) + 11206 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_11219 (n : ℕ) (h : n % 12500 = 11219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 100288 := by
    rw [show n = 12500 * (n / 12500) + 11219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_11271 (n : ℕ) (h : n % 12500 = 11271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 302848 := by
    rw [show n = 12500 * (n / 12500) + 11271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_11291 (n : ℕ) (h : n % 12500 = 11291) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 144448 := by
    rw [show n = 12500 * (n / 12500) + 11291 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_11311 (n : ℕ) (h : n % 12500 = 11311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 706048 := by
    rw [show n = 12500 * (n / 12500) + 11311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_11319 (n : ℕ) (h : n % 12500 = 11319) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 748288 := by
    rw [show n = 12500 * (n / 12500) + 11319 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_11326 (n : ℕ) (h : n % 12500 = 11326) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 780864 := by
    rw [show n = 12500 * (n / 12500) + 11326 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_11423 (n : ℕ) (h : n % 12500 = 11423) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 340608 := by
    rw [show n = 12500 * (n / 12500) + 11423 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_11426 (n : ℕ) (h : n % 12500 = 11426) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 724864 := by
    rw [show n = 12500 * (n / 12500) + 11426 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_11490 (n : ℕ) (h : n % 12500 = 11490) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 580224 := by
    rw [show n = 12500 * (n / 12500) + 11490 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_11491 (n : ℕ) (h : n % 12500 = 11491) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 160448 := by
    rw [show n = 12500 * (n / 12500) + 11491 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_11719 (n : ℕ) (h : n % 12500 = 11719) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 340288 := by
    rw [show n = 12500 * (n / 12500) + 11719 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_11771 (n : ℕ) (h : n % 12500 = 11771) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 342848 := by
    rw [show n = 12500 * (n / 12500) + 11771 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_11791 (n : ℕ) (h : n % 12500 = 11791) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 184448 := by
    rw [show n = 12500 * (n / 12500) + 11791 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_11811 (n : ℕ) (h : n % 12500 = 11811) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 746048 := by
    rw [show n = 12500 * (n / 12500) + 11811 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_11819 (n : ℕ) (h : n % 12500 = 11819) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 988288 := by
    rw [show n = 12500 * (n / 12500) + 11819 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_11826 (n : ℕ) (h : n % 12500 = 11826) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 500864 := by
    rw [show n = 12500 * (n / 12500) + 11826 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_11923 (n : ℕ) (h : n % 12500 = 11923) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 180608 := by
    rw [show n = 12500 * (n / 12500) + 11923 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_11966 (n : ℕ) (h : n % 12500 = 11966) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 942464 := by
    rw [show n = 12500 * (n / 12500) + 11966 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 9 by norm_num; omega]
  decide

lemma OMA.A387907.c_11990 (n : ℕ) (h : n % 12500 = 11990) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 100224 := by
    rw [show n = 12500 * (n / 12500) + 11990 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

lemma OMA.A387907.c_12206 (n : ℕ) (h : n % 12500 = 12206) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 568064 := by
    rw [show n = 12500 * (n / 12500) + 12206 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_12219 (n : ℕ) (h : n % 12500 = 12219) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 580288 := by
    rw [show n = 12500 * (n / 12500) + 12219 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_12271 (n : ℕ) (h : n % 12500 = 12271) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 382848 := by
    rw [show n = 12500 * (n / 12500) + 12271 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 3 by norm_num; omega]
  decide

lemma OMA.A387907.c_12311 (n : ℕ) (h : n % 12500 = 12311) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 786048 := by
    rw [show n = 12500 * (n / 12500) + 12311 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 7 by norm_num; omega]
  decide

lemma OMA.A387907.c_12399 (n : ℕ) (h : n % 12500 = 12399) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 506688 := by
    rw [show n = 12500 * (n / 12500) + 12399 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 5 by norm_num; omega]
  decide

lemma OMA.A387907.c_12426 (n : ℕ) (h : n % 12500 = 12426) : ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 164864 := by
    rw [show n = 12500 * (n / 12500) + 12426 by omega, OMA.A387907.period _ _ (by norm_num)]
    decide +kernel
  apply OMA.A387907.digit 5
  generalize 2 ^ n = x at ht
  rw [show x / 10 ^ 5 % 10 = 1 by norm_num; omega]
  decide

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a387907_R1_H2_R1.H1 := by
  intro n _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A387907.c_223 n h
  · exact OMA.A387907.c_326 n h
  · exact OMA.A387907.c_343 n h
  · exact OMA.A387907.c_399 n h
  · exact OMA.A387907.c_466 n h
  · exact OMA.A387907.c_490 n h
  · exact OMA.A387907.c_723 n h
  · exact OMA.A387907.c_791 n h
  · exact OMA.A387907.c_819 n h
  · exact OMA.A387907.c_843 n h
  · exact OMA.A387907.c_899 n h
  · exact OMA.A387907.c_923 n h
  · exact OMA.A387907.c_966 n h
  · exact OMA.A387907.c_991 n h
  · exact OMA.A387907.c_1206 n h
  · exact OMA.A387907.c_1219 n h
  · exact OMA.A387907.c_1271 n h
  · exact OMA.A387907.c_1291 n h
  · exact OMA.A387907.c_1311 n h
  · exact OMA.A387907.c_1319 n h
  · exact OMA.A387907.c_1326 n h
  · exact OMA.A387907.c_1423 n h
  · exact OMA.A387907.c_1426 n h
  · exact OMA.A387907.c_1490 n h
  · exact OMA.A387907.c_1491 n h
  · exact OMA.A387907.c_1719 n h
  · exact OMA.A387907.c_1771 n h
  · exact OMA.A387907.c_1791 n h
  · exact OMA.A387907.c_1811 n h
  · exact OMA.A387907.c_1819 n h
  · exact OMA.A387907.c_1826 n h
  · exact OMA.A387907.c_1923 n h
  · exact OMA.A387907.c_1966 n h
  · exact OMA.A387907.c_1990 n h
  · exact OMA.A387907.c_2206 n h
  · exact OMA.A387907.c_2219 n h
  · exact OMA.A387907.c_2271 n h
  · exact OMA.A387907.c_2311 n h
  · exact OMA.A387907.c_2399 n h
  · exact OMA.A387907.c_2426 n h
  · exact OMA.A387907.c_2723 n h
  · exact OMA.A387907.c_2826 n h
  · exact OMA.A387907.c_2843 n h
  · exact OMA.A387907.c_2899 n h
  · exact OMA.A387907.c_2966 n h
  · exact OMA.A387907.c_2990 n h
  · exact OMA.A387907.c_3223 n h
  · exact OMA.A387907.c_3291 n h
  · exact OMA.A387907.c_3319 n h
  · exact OMA.A387907.c_3343 n h
  · exact OMA.A387907.c_3399 n h
  · exact OMA.A387907.c_3423 n h
  · exact OMA.A387907.c_3466 n h
  · exact OMA.A387907.c_3491 n h
  · exact OMA.A387907.c_3706 n h
  · exact OMA.A387907.c_3719 n h
  · exact OMA.A387907.c_3771 n h
  · exact OMA.A387907.c_3791 n h
  · exact OMA.A387907.c_3811 n h
  · exact OMA.A387907.c_3819 n h
  · exact OMA.A387907.c_3826 n h
  · exact OMA.A387907.c_3923 n h
  · exact OMA.A387907.c_3926 n h
  · exact OMA.A387907.c_3990 n h
  · exact OMA.A387907.c_3991 n h
  · exact OMA.A387907.c_4219 n h
  · exact OMA.A387907.c_4271 n h
  · exact OMA.A387907.c_4291 n h
  · exact OMA.A387907.c_4311 n h
  · exact OMA.A387907.c_4319 n h
  · exact OMA.A387907.c_4326 n h
  · exact OMA.A387907.c_4423 n h
  · exact OMA.A387907.c_4466 n h
  · exact OMA.A387907.c_4490 n h
  · exact OMA.A387907.c_4706 n h
  · exact OMA.A387907.c_4719 n h
  · exact OMA.A387907.c_4771 n h
  · exact OMA.A387907.c_4811 n h
  · exact OMA.A387907.c_4899 n h
  · exact OMA.A387907.c_4926 n h
  · exact OMA.A387907.c_5223 n h
  · exact OMA.A387907.c_5326 n h
  · exact OMA.A387907.c_5343 n h
  · exact OMA.A387907.c_5399 n h
  · exact OMA.A387907.c_5466 n h
  · exact OMA.A387907.c_5490 n h
  · exact OMA.A387907.c_5723 n h
  · exact OMA.A387907.c_5791 n h
  · exact OMA.A387907.c_5819 n h
  · exact OMA.A387907.c_5843 n h
  · exact OMA.A387907.c_5899 n h
  · exact OMA.A387907.c_5923 n h
  · exact OMA.A387907.c_5966 n h
  · exact OMA.A387907.c_5991 n h
  · exact OMA.A387907.c_6206 n h
  · exact OMA.A387907.c_6219 n h
  · exact OMA.A387907.c_6271 n h
  · exact OMA.A387907.c_6291 n h
  · exact OMA.A387907.c_6311 n h
  · exact OMA.A387907.c_6319 n h
  · exact OMA.A387907.c_6326 n h
  · exact OMA.A387907.c_6423 n h
  · exact OMA.A387907.c_6426 n h
  · exact OMA.A387907.c_6490 n h
  · exact OMA.A387907.c_6491 n h
  · exact OMA.A387907.c_6719 n h
  · exact OMA.A387907.c_6771 n h
  · exact OMA.A387907.c_6791 n h
  · exact OMA.A387907.c_6811 n h
  · exact OMA.A387907.c_6819 n h
  · exact OMA.A387907.c_6826 n h
  · exact OMA.A387907.c_6923 n h
  · exact OMA.A387907.c_6966 n h
  · exact OMA.A387907.c_6990 n h
  · exact OMA.A387907.c_7206 n h
  · exact OMA.A387907.c_7219 n h
  · exact OMA.A387907.c_7271 n h
  · exact OMA.A387907.c_7311 n h
  · exact OMA.A387907.c_7399 n h
  · exact OMA.A387907.c_7426 n h
  · exact OMA.A387907.c_7723 n h
  · exact OMA.A387907.c_7826 n h
  · exact OMA.A387907.c_7843 n h
  · exact OMA.A387907.c_7899 n h
  · exact OMA.A387907.c_7966 n h
  · exact OMA.A387907.c_7990 n h
  · exact OMA.A387907.c_8223 n h
  · exact OMA.A387907.c_8291 n h
  · exact OMA.A387907.c_8319 n h
  · exact OMA.A387907.c_8343 n h
  · exact OMA.A387907.c_8399 n h
  · exact OMA.A387907.c_8423 n h
  · exact OMA.A387907.c_8466 n h
  · exact OMA.A387907.c_8491 n h
  · exact OMA.A387907.c_8706 n h
  · exact OMA.A387907.c_8719 n h
  · exact OMA.A387907.c_8771 n h
  · exact OMA.A387907.c_8791 n h
  · exact OMA.A387907.c_8811 n h
  · exact OMA.A387907.c_8819 n h
  · exact OMA.A387907.c_8826 n h
  · exact OMA.A387907.c_8923 n h
  · exact OMA.A387907.c_8926 n h
  · exact OMA.A387907.c_8990 n h
  · exact OMA.A387907.c_8991 n h
  · exact OMA.A387907.c_9219 n h
  · exact OMA.A387907.c_9271 n h
  · exact OMA.A387907.c_9291 n h
  · exact OMA.A387907.c_9311 n h
  · exact OMA.A387907.c_9319 n h
  · exact OMA.A387907.c_9326 n h
  · exact OMA.A387907.c_9423 n h
  · exact OMA.A387907.c_9466 n h
  · exact OMA.A387907.c_9490 n h
  · exact OMA.A387907.c_9706 n h
  · exact OMA.A387907.c_9719 n h
  · exact OMA.A387907.c_9771 n h
  · exact OMA.A387907.c_9811 n h
  · exact OMA.A387907.c_9899 n h
  · exact OMA.A387907.c_9926 n h
  · exact OMA.A387907.c_10223 n h
  · exact OMA.A387907.c_10326 n h
  · exact OMA.A387907.c_10343 n h
  · exact OMA.A387907.c_10399 n h
  · exact OMA.A387907.c_10466 n h
  · exact OMA.A387907.c_10490 n h
  · exact OMA.A387907.c_10723 n h
  · exact OMA.A387907.c_10791 n h
  · exact OMA.A387907.c_10819 n h
  · exact OMA.A387907.c_10843 n h
  · exact OMA.A387907.c_10899 n h
  · exact OMA.A387907.c_10923 n h
  · exact OMA.A387907.c_10966 n h
  · exact OMA.A387907.c_10991 n h
  · exact OMA.A387907.c_11206 n h
  · exact OMA.A387907.c_11219 n h
  · exact OMA.A387907.c_11271 n h
  · exact OMA.A387907.c_11291 n h
  · exact OMA.A387907.c_11311 n h
  · exact OMA.A387907.c_11319 n h
  · exact OMA.A387907.c_11326 n h
  · exact OMA.A387907.c_11423 n h
  · exact OMA.A387907.c_11426 n h
  · exact OMA.A387907.c_11490 n h
  · exact OMA.A387907.c_11491 n h
  · exact OMA.A387907.c_11719 n h
  · exact OMA.A387907.c_11771 n h
  · exact OMA.A387907.c_11791 n h
  · exact OMA.A387907.c_11811 n h
  · exact OMA.A387907.c_11819 n h
  · exact OMA.A387907.c_11826 n h
  · exact OMA.A387907.c_11923 n h
  · exact OMA.A387907.c_11966 n h
  · exact OMA.A387907.c_11990 n h
  · exact OMA.A387907.c_12206 n h
  · exact OMA.A387907.c_12219 n h
  · exact OMA.A387907.c_12271 n h
  · exact OMA.A387907.c_12311 n h
  · exact OMA.A387907.c_12399 n h
  · exact OMA.A387907.c_12426 n h
