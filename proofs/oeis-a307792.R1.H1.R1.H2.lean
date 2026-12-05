import OMAReductions.R_oeis_a307792_R1_H1_R1
import Mathlib
/-! A digit `0` of `T = n(n+1)/2` makes the digit product `0`; a digit `4` or `8` makes it divisible
by `4`, while `4 ∤ n`. The digit at position `p` is fixed by `n mod 2·10^(p+1)`. -/
lemma OMA.A307792.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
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

lemma OMA.A307792.core (n X p d : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hpos : 0 < X / 10 ^ p)
    (hd : X / 10 ^ p % 10 = d) (hdv : d = 0 ∨ d = 5)
    (h : (Nat.digits 10 X).prod = n) : False := by
  have hmem := OMA.A307792.digit p X hpos
  rw [hd] at hmem
  have hdvd : d ∣ (Nat.digits 10 X).prod := List.dvd_prod hmem
  rw [h] at hdvd
  rcases hdv with rfl | rfl
  · rw [zero_dvd_iff] at hdvd; omega
  · exact h4 hdvd

lemma OMA.A307792.facts (u v w : ℕ) :
    0 < 2^u * 3^v * 7^w ∧ ¬ 5 ∣ 2^u * 3^v * 7^w := by
  refine ⟨by positivity, fun h => ?_⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h with h | h
  · rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h with h | h
    · have := Nat.prime_five.dvd_of_dvd_pow h; omega
    · have := Nat.prime_five.dvd_of_dvd_pow h; omega
  · have := Nat.prime_five.dvd_of_dvd_pow h; omega


lemma OMA.A307792.c200_17 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 17)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 17 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 35 * q) + 306 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 35 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_22 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 22)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 22 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 45 * q) + 506 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 45 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_26 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 26)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 26 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 53 * q) + 702 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 53 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_28 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 28)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 28 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 57 * q) + 812 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 57 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_37 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 37)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 37 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 75 * q) + 1406 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 75 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_42 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 42)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 42 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 85 * q) + 1806 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 85 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_57 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 57)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 57 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 115 * q) + 3306 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 115 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_62 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 62)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 62 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 125 * q) + 3906 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 125 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_71 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 71)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 71 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 143 * q) + 5112 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 143 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_73 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 73)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 73 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 147 * q) + 5402 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 147 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_77 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 77)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 77 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 155 * q) + 6006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 155 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_82 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 82)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 82 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 165 * q) + 6806 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 165 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_96 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 96)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 96 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 193 * q) + 9312 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 193 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_97 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 97)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 97 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 195 * q) + 9506 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 195 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_98 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 98)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 98 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 197 * q) + 9702 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 197 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_101 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 101)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 101 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 203 * q) + 10302 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 203 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_102 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 102)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 102 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 205 * q) + 10506 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 205 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_103 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 103)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 103 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 207 * q) + 10712 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 207 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_117 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 117)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 117 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 235 * q) + 13806 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 235 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_122 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 122)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 122 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 245 * q) + 15006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 245 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_126 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 126)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 126 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 253 * q) + 16002 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 253 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_128 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 128)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 128 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 257 * q) + 16512 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 257 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_137 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 137)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 137 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 275 * q) + 18906 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 275 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_142 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 142)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 142 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 285 * q) + 20306 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 285 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_157 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 157)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 157 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 315 * q) + 24806 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 315 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_162 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 162)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 162 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 325 * q) + 26406 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 325 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_171 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 171)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 171 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 343 * q) + 29412 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 343 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_173 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 173)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 173 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 347 * q) + 30102 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 347 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_177 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 177)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 177 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 355 * q) + 31506 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 355 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_182 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 182)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 182 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 365 * q) + 33306 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 365 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_196 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 196)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 196 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 393 * q) + 38612 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 393 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_197 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 197)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 197 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 395 * q) + 39006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 395 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c200_198 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 200 = 198)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 200 * q + 198 := ⟨n / 200, by omega⟩
  have e : n * (n + 1) = 200 * (200 * q * q + 397 * q) + 39402 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 200 * q * q + 397 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 1 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H2 := by
  intro u v w n hr h
  obtain ⟨hn, h4⟩ := OMA.A307792.facts u v w
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.A307792.c200_17 n hn h4 hr h
  · exact OMA.A307792.c200_22 n hn h4 hr h
  · exact OMA.A307792.c200_26 n hn h4 hr h
  · exact OMA.A307792.c200_28 n hn h4 hr h
  · exact OMA.A307792.c200_37 n hn h4 hr h
  · exact OMA.A307792.c200_42 n hn h4 hr h
  · exact OMA.A307792.c200_57 n hn h4 hr h
  · exact OMA.A307792.c200_62 n hn h4 hr h
  · exact OMA.A307792.c200_71 n hn h4 hr h
  · exact OMA.A307792.c200_73 n hn h4 hr h
  · exact OMA.A307792.c200_77 n hn h4 hr h
  · exact OMA.A307792.c200_82 n hn h4 hr h
  · exact OMA.A307792.c200_96 n hn h4 hr h
  · exact OMA.A307792.c200_97 n hn h4 hr h
  · exact OMA.A307792.c200_98 n hn h4 hr h
  · exact OMA.A307792.c200_101 n hn h4 hr h
  · exact OMA.A307792.c200_102 n hn h4 hr h
  · exact OMA.A307792.c200_103 n hn h4 hr h
  · exact OMA.A307792.c200_117 n hn h4 hr h
  · exact OMA.A307792.c200_122 n hn h4 hr h
  · exact OMA.A307792.c200_126 n hn h4 hr h
  · exact OMA.A307792.c200_128 n hn h4 hr h
  · exact OMA.A307792.c200_137 n hn h4 hr h
  · exact OMA.A307792.c200_142 n hn h4 hr h
  · exact OMA.A307792.c200_157 n hn h4 hr h
  · exact OMA.A307792.c200_162 n hn h4 hr h
  · exact OMA.A307792.c200_171 n hn h4 hr h
  · exact OMA.A307792.c200_173 n hn h4 hr h
  · exact OMA.A307792.c200_177 n hn h4 hr h
  · exact OMA.A307792.c200_182 n hn h4 hr h
  · exact OMA.A307792.c200_196 n hn h4 hr h
  · exact OMA.A307792.c200_197 n hn h4 hr h
  · exact OMA.A307792.c200_198 n hn h4 hr h
