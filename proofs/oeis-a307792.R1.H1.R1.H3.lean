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


lemma OMA.A307792.c2000_32 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 32)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 32 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 65 * q) + 1056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 65 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_33 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 33)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 33 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 67 * q) + 1122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 67 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_46 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 46)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 46 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 93 * q) + 2162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 93 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_56 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 56)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 56 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 113 * q) + 3192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 113 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_63 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 63)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 63 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 127 * q) + 4032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 127 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_78 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 78)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 78 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 157 * q) + 6162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 157 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_118 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 118)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 118 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 237 * q) + 14042 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 237 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_138 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 138)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 138 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 277 * q) + 19182 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 277 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_141 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 141)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 141 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 283 * q) + 20022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 283 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_148 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 148)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 148 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 297 * q) + 22052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 297 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_158 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 158)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 158 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 317 * q) + 25122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 317 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_161 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 161)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 161 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 323 * q) + 26082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 323 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_167 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 167)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 167 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 335 * q) + 28056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 335 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_176 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 176)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 176 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 353 * q) + 31152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 353 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_187 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 187)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 187 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 375 * q) + 35156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 375 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_192 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 192)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 192 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 385 * q) + 37056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 385 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_202 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 202)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 202 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 405 * q) + 41006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 405 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_207 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 207)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 207 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 415 * q) + 43056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 415 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_212 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 212)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 212 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 425 * q) + 45156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 425 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_221 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 221)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 221 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 443 * q) + 49062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 443 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_232 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 232)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 232 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 465 * q) + 54056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 465 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_266 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 266)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 266 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 533 * q) + 71022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 533 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_268 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 268)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 268 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 537 * q) + 72092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 537 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_286 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 286)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 286 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 573 * q) + 82082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 573 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_293 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 293)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 293 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 587 * q) + 86142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 587 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_308 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 308)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 308 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 617 * q) + 95172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 617 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_311 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 311)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 311 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 623 * q) + 97032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 623 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_316 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 316)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 316 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 633 * q) + 100172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 633 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_346 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 346)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 346 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 693 * q) + 120062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 693 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_356 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 356)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 356 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 713 * q) + 127092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 713 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_363 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 363)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 363 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 727 * q) + 132132 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 727 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_367 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 367)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 367 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 735 * q) + 135056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 735 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_383 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 383)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 383 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 767 * q) + 147072 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 767 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_387 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 387)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 387 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 775 * q) + 150156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 775 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_392 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 392)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 392 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 785 * q) + 154056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 785 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_402 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 402)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 402 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 805 * q) + 162006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 805 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_407 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 407)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 407 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 815 * q) + 166056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 815 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_412 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 412)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 412 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 825 * q) + 170156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 825 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_418 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 418)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 418 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 837 * q) + 175142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 837 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_431 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 431)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 431 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 863 * q) + 186192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 863 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_432 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 432)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 432 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 865 * q) + 187056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 865 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_448 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 448)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 448 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 897 * q) + 201152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 897 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_476 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 476)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 476 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 953 * q) + 227052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 953 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_523 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 523)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 523 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1047 * q) + 274052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1047 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_551 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 551)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 551 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1103 * q) + 304152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1103 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_567 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 567)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 567 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1135 * q) + 322056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1135 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_568 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 568)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 568 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1137 * q) + 323192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1137 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_581 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 581)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 581 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1163 * q) + 338142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1163 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_587 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 587)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 587 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1175 * q) + 345156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1175 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_592 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 592)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 592 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1185 * q) + 351056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1185 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_602 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 602)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 602 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1205 * q) + 363006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1205 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_607 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 607)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 607 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1215 * q) + 369056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1215 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_612 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 612)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 612 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1225 * q) + 375156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1225 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_616 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 616)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 616 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1233 * q) + 380072 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1233 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_632 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 632)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 632 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1265 * q) + 400056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1265 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_636 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 636)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 636 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1273 * q) + 405132 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1273 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_643 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 643)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 643 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1287 * q) + 414092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1287 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_653 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 653)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 653 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1307 * q) + 427062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1307 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_683 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 683)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 683 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1367 * q) + 467172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1367 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_688 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 688)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 688 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1377 * q) + 474032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1377 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_691 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 691)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 691 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1383 * q) + 478172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1383 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_706 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 706)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 706 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1413 * q) + 499142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1413 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_713 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 713)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 713 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1427 * q) + 509082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1427 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_731 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 731)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 731 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1463 * q) + 535092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1463 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_733 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 733)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 733 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1467 * q) + 538022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1467 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_767 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 767)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 767 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1535 * q) + 589056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1535 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_778 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 778)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 778 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1557 * q) + 606062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1557 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_787 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 787)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 787 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1575 * q) + 620156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1575 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_792 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 792)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 792 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1585 * q) + 628056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1585 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_802 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 802)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 802 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1605 * q) + 644006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1605 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_807 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 807)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 807 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1615 * q) + 652056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1615 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_812 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 812)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 812 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1625 * q) + 660156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1625 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_823 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 823)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 823 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1647 * q) + 678152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1647 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_832 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 832)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 832 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1665 * q) + 693056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1665 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_838 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 838)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 838 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1677 * q) + 703082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1677 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_841 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 841)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 841 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1683 * q) + 708122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1683 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_851 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 851)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 851 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1703 * q) + 725052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1703 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_858 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 858)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 858 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1717 * q) + 737022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1717 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_861 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 861)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 861 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1723 * q) + 742182 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1723 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_881 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 881)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 881 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1763 * q) + 777042 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1763 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_921 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 921)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 921 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1843 * q) + 849162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1843 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_936 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 936)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 936 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1873 * q) + 877032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1873 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_943 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 943)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 943 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1887 * q) + 890192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1887 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_953 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 953)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 953 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1907 * q) + 909162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1907 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_966 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 966)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 966 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1933 * q) + 934122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1933 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_967 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 967)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 967 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1935 * q) + 936056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1935 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_986 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 986)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 986 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1973 * q) + 973182 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1973 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_987 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 987)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 987 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1975 * q) + 975156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1975 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_988 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 988)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 988 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1977 * q) + 977132 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1977 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_991 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 991)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 991 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1983 * q) + 983072 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1983 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_992 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 992)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 992 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1985 * q) + 985056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1985 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_993 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 993)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 993 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1987 * q) + 987042 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1987 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1001 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1001)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1001 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2003 * q) + 1003002 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2003 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1002 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1002)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1002 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2005 * q) + 1005006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2005 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1003 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1003)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1003 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2007 * q) + 1007012 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2007 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1006 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1006)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1006 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2013 * q) + 1013042 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2013 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1007 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1007)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1007 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2015 * q) + 1015056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2015 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1008 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1008)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1008 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2017 * q) + 1017072 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2017 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1011 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1011)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1011 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2023 * q) + 1023132 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2023 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1012 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1012)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1012 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2025 * q) + 1025156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2025 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1013 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1013)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1013 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2027 * q) + 1027182 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2027 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1032 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1032)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1032 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2065 * q) + 1066056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2065 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1033 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1033)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1033 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2067 * q) + 1068122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2067 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1046 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1046)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1046 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2093 * q) + 1095162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2093 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1056 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1056)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1056 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2113 * q) + 1116192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2113 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1063 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1063)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1063 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2127 * q) + 1131032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2127 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1078 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1078)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1078 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2157 * q) + 1163162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2157 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1118 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1118)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1118 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2237 * q) + 1251042 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2237 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1138 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1138)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1138 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2277 * q) + 1296182 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2277 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1141 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1141)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1141 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2283 * q) + 1303022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2283 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1148 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1148)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1148 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2297 * q) + 1319052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2297 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1158 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1158)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1158 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2317 * q) + 1342122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2317 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1161 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1161)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1161 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2323 * q) + 1349082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2323 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1167 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1167)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1167 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2335 * q) + 1363056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2335 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1176 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1176)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1176 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2353 * q) + 1384152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2353 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1187 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1187)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1187 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2375 * q) + 1410156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2375 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1192 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1192)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1192 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2385 * q) + 1422056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2385 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1202 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1202)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1202 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2405 * q) + 1446006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2405 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1207 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1207)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1207 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2415 * q) + 1458056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2415 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1212 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1212)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1212 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2425 * q) + 1470156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2425 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1221 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1221)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1221 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2443 * q) + 1492062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2443 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1232 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1232)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1232 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2465 * q) + 1519056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2465 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1266 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1266)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1266 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2533 * q) + 1604022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2533 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1268 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1268)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1268 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2537 * q) + 1609092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2537 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1286 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1286)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1286 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2573 * q) + 1655082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2573 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1293 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1293)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1293 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2587 * q) + 1673142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2587 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1308 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1308)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1308 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2617 * q) + 1712172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2617 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1311 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1311)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1311 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2623 * q) + 1720032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2623 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1316 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1316)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1316 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2633 * q) + 1733172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2633 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1346 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1346)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1346 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2693 * q) + 1813062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2693 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1356 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1356)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1356 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2713 * q) + 1840092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2713 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1363 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1363)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1363 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2727 * q) + 1859132 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2727 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1367 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1367)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1367 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2735 * q) + 1870056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2735 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1383 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1383)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1383 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2767 * q) + 1914072 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2767 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1387 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1387)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1387 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2775 * q) + 1925156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2775 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1392 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1392)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1392 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2785 * q) + 1939056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2785 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1402 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1402)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1402 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2805 * q) + 1967006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2805 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1407 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1407)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1407 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2815 * q) + 1981056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2815 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1412 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1412)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1412 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2825 * q) + 1995156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2825 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1418 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1418)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1418 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2837 * q) + 2012142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2837 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1431 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1431)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1431 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2863 * q) + 2049192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2863 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1432 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1432)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1432 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2865 * q) + 2052056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2865 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1448 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1448)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1448 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2897 * q) + 2098152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2897 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1476 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1476)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1476 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2953 * q) + 2180052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2953 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1523 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1523)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1523 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3047 * q) + 2321052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3047 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1551 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1551)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1551 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3103 * q) + 2407152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3103 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1567 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1567)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1567 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3135 * q) + 2457056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3135 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1568 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1568)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1568 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3137 * q) + 2460192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3137 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1581 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1581)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1581 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3163 * q) + 2501142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3163 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1587 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1587)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1587 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3175 * q) + 2520156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3175 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1592 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1592)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1592 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3185 * q) + 2536056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3185 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1602 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1602)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1602 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3205 * q) + 2568006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3205 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1607 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1607)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1607 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3215 * q) + 2584056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3215 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1612 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1612)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1612 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3225 * q) + 2600156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3225 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1616 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1616)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1616 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3233 * q) + 2613072 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3233 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1632 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1632)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1632 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3265 * q) + 2665056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3265 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1636 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1636)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1636 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3273 * q) + 2678132 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3273 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1643 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1643)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1643 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3287 * q) + 2701092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3287 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1653 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1653)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1653 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3307 * q) + 2734062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3307 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1683 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1683)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1683 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3367 * q) + 2834172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3367 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1688 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1688)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1688 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3377 * q) + 2851032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3377 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1691 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1691)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1691 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3383 * q) + 2861172 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3383 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1706 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1706)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1706 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3413 * q) + 2912142 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3413 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1713 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1713)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1713 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3427 * q) + 2936082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3427 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1731 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1731)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1731 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3463 * q) + 2998092 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3463 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1733 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1733)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1733 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3467 * q) + 3005022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3467 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1767 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1767)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1767 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3535 * q) + 3124056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3535 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1778 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1778)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1778 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3557 * q) + 3163062 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3557 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1787 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1787)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1787 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3575 * q) + 3195156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3575 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1792 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1792)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1792 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3585 * q) + 3213056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3585 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1802 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1802)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1802 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3605 * q) + 3249006 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3605 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1807 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1807)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1807 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3615 * q) + 3267056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3615 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1812 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1812)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1812 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3625 * q) + 3285156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3625 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1823 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1823)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1823 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3647 * q) + 3325152 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3647 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1832 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1832)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1832 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3665 * q) + 3358056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3665 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1838 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1838)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1838 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3677 * q) + 3380082 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3677 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1841 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1841)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1841 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3683 * q) + 3391122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3683 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1851 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1851)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1851 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3703 * q) + 3428052 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3703 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1858 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1858)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1858 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3717 * q) + 3454022 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3717 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1861 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1861)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1861 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3723 * q) + 3465182 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3723 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1881 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1881)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1881 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3763 * q) + 3540042 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3763 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1921 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1921)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1921 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3843 * q) + 3692162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3843 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1936 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1936)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1936 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3873 * q) + 3750032 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3873 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1943 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1943)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1943 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3887 * q) + 3777192 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3887 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1953 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1953)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1953 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3907 * q) + 3816162 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3907 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1966 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1966)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1966 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3933 * q) + 3867122 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3933 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1967 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1967)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1967 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3935 * q) + 3871056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3935 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 5 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1986 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1986)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1986 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3973 * q) + 3946182 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3973 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1987 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1987)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1987 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3975 * q) + 3950156 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3975 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1988 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1988)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1988 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3977 * q) + 3954132 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3977 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1991 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1991)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1991 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3983 * q) + 3966072 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3983 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1992 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1992)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1992 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3985 * q) + 3970056 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3985 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1993 (n : ℕ) (hn : 0 < n) (h4 : ¬ 5 ∣ n) (hr : n % 2000 = 1993)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1993 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3987 * q) + 3974042 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3987 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H3 := by
  intro u v w n hr h
  obtain ⟨hn, h4⟩ := OMA.A307792.facts u v w
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.A307792.c2000_32 n hn h4 hr h
  · exact OMA.A307792.c2000_33 n hn h4 hr h
  · exact OMA.A307792.c2000_46 n hn h4 hr h
  · exact OMA.A307792.c2000_56 n hn h4 hr h
  · exact OMA.A307792.c2000_63 n hn h4 hr h
  · exact OMA.A307792.c2000_78 n hn h4 hr h
  · exact OMA.A307792.c2000_118 n hn h4 hr h
  · exact OMA.A307792.c2000_138 n hn h4 hr h
  · exact OMA.A307792.c2000_141 n hn h4 hr h
  · exact OMA.A307792.c2000_148 n hn h4 hr h
  · exact OMA.A307792.c2000_158 n hn h4 hr h
  · exact OMA.A307792.c2000_161 n hn h4 hr h
  · exact OMA.A307792.c2000_167 n hn h4 hr h
  · exact OMA.A307792.c2000_176 n hn h4 hr h
  · exact OMA.A307792.c2000_187 n hn h4 hr h
  · exact OMA.A307792.c2000_192 n hn h4 hr h
  · exact OMA.A307792.c2000_202 n hn h4 hr h
  · exact OMA.A307792.c2000_207 n hn h4 hr h
  · exact OMA.A307792.c2000_212 n hn h4 hr h
  · exact OMA.A307792.c2000_221 n hn h4 hr h
  · exact OMA.A307792.c2000_232 n hn h4 hr h
  · exact OMA.A307792.c2000_266 n hn h4 hr h
  · exact OMA.A307792.c2000_268 n hn h4 hr h
  · exact OMA.A307792.c2000_286 n hn h4 hr h
  · exact OMA.A307792.c2000_293 n hn h4 hr h
  · exact OMA.A307792.c2000_308 n hn h4 hr h
  · exact OMA.A307792.c2000_311 n hn h4 hr h
  · exact OMA.A307792.c2000_316 n hn h4 hr h
  · exact OMA.A307792.c2000_346 n hn h4 hr h
  · exact OMA.A307792.c2000_356 n hn h4 hr h
  · exact OMA.A307792.c2000_363 n hn h4 hr h
  · exact OMA.A307792.c2000_367 n hn h4 hr h
  · exact OMA.A307792.c2000_383 n hn h4 hr h
  · exact OMA.A307792.c2000_387 n hn h4 hr h
  · exact OMA.A307792.c2000_392 n hn h4 hr h
  · exact OMA.A307792.c2000_402 n hn h4 hr h
  · exact OMA.A307792.c2000_407 n hn h4 hr h
  · exact OMA.A307792.c2000_412 n hn h4 hr h
  · exact OMA.A307792.c2000_418 n hn h4 hr h
  · exact OMA.A307792.c2000_431 n hn h4 hr h
  · exact OMA.A307792.c2000_432 n hn h4 hr h
  · exact OMA.A307792.c2000_448 n hn h4 hr h
  · exact OMA.A307792.c2000_476 n hn h4 hr h
  · exact OMA.A307792.c2000_523 n hn h4 hr h
  · exact OMA.A307792.c2000_551 n hn h4 hr h
  · exact OMA.A307792.c2000_567 n hn h4 hr h
  · exact OMA.A307792.c2000_568 n hn h4 hr h
  · exact OMA.A307792.c2000_581 n hn h4 hr h
  · exact OMA.A307792.c2000_587 n hn h4 hr h
  · exact OMA.A307792.c2000_592 n hn h4 hr h
  · exact OMA.A307792.c2000_602 n hn h4 hr h
  · exact OMA.A307792.c2000_607 n hn h4 hr h
  · exact OMA.A307792.c2000_612 n hn h4 hr h
  · exact OMA.A307792.c2000_616 n hn h4 hr h
  · exact OMA.A307792.c2000_632 n hn h4 hr h
  · exact OMA.A307792.c2000_636 n hn h4 hr h
  · exact OMA.A307792.c2000_643 n hn h4 hr h
  · exact OMA.A307792.c2000_653 n hn h4 hr h
  · exact OMA.A307792.c2000_683 n hn h4 hr h
  · exact OMA.A307792.c2000_688 n hn h4 hr h
  · exact OMA.A307792.c2000_691 n hn h4 hr h
  · exact OMA.A307792.c2000_706 n hn h4 hr h
  · exact OMA.A307792.c2000_713 n hn h4 hr h
  · exact OMA.A307792.c2000_731 n hn h4 hr h
  · exact OMA.A307792.c2000_733 n hn h4 hr h
  · exact OMA.A307792.c2000_767 n hn h4 hr h
  · exact OMA.A307792.c2000_778 n hn h4 hr h
  · exact OMA.A307792.c2000_787 n hn h4 hr h
  · exact OMA.A307792.c2000_792 n hn h4 hr h
  · exact OMA.A307792.c2000_802 n hn h4 hr h
  · exact OMA.A307792.c2000_807 n hn h4 hr h
  · exact OMA.A307792.c2000_812 n hn h4 hr h
  · exact OMA.A307792.c2000_823 n hn h4 hr h
  · exact OMA.A307792.c2000_832 n hn h4 hr h
  · exact OMA.A307792.c2000_838 n hn h4 hr h
  · exact OMA.A307792.c2000_841 n hn h4 hr h
  · exact OMA.A307792.c2000_851 n hn h4 hr h
  · exact OMA.A307792.c2000_858 n hn h4 hr h
  · exact OMA.A307792.c2000_861 n hn h4 hr h
  · exact OMA.A307792.c2000_881 n hn h4 hr h
  · exact OMA.A307792.c2000_921 n hn h4 hr h
  · exact OMA.A307792.c2000_936 n hn h4 hr h
  · exact OMA.A307792.c2000_943 n hn h4 hr h
  · exact OMA.A307792.c2000_953 n hn h4 hr h
  · exact OMA.A307792.c2000_966 n hn h4 hr h
  · exact OMA.A307792.c2000_967 n hn h4 hr h
  · exact OMA.A307792.c2000_986 n hn h4 hr h
  · exact OMA.A307792.c2000_987 n hn h4 hr h
  · exact OMA.A307792.c2000_988 n hn h4 hr h
  · exact OMA.A307792.c2000_991 n hn h4 hr h
  · exact OMA.A307792.c2000_992 n hn h4 hr h
  · exact OMA.A307792.c2000_993 n hn h4 hr h
  · exact OMA.A307792.c2000_1001 n hn h4 hr h
  · exact OMA.A307792.c2000_1002 n hn h4 hr h
  · exact OMA.A307792.c2000_1003 n hn h4 hr h
  · exact OMA.A307792.c2000_1006 n hn h4 hr h
  · exact OMA.A307792.c2000_1007 n hn h4 hr h
  · exact OMA.A307792.c2000_1008 n hn h4 hr h
  · exact OMA.A307792.c2000_1011 n hn h4 hr h
  · exact OMA.A307792.c2000_1012 n hn h4 hr h
  · exact OMA.A307792.c2000_1013 n hn h4 hr h
  · exact OMA.A307792.c2000_1032 n hn h4 hr h
  · exact OMA.A307792.c2000_1033 n hn h4 hr h
  · exact OMA.A307792.c2000_1046 n hn h4 hr h
  · exact OMA.A307792.c2000_1056 n hn h4 hr h
  · exact OMA.A307792.c2000_1063 n hn h4 hr h
  · exact OMA.A307792.c2000_1078 n hn h4 hr h
  · exact OMA.A307792.c2000_1118 n hn h4 hr h
  · exact OMA.A307792.c2000_1138 n hn h4 hr h
  · exact OMA.A307792.c2000_1141 n hn h4 hr h
  · exact OMA.A307792.c2000_1148 n hn h4 hr h
  · exact OMA.A307792.c2000_1158 n hn h4 hr h
  · exact OMA.A307792.c2000_1161 n hn h4 hr h
  · exact OMA.A307792.c2000_1167 n hn h4 hr h
  · exact OMA.A307792.c2000_1176 n hn h4 hr h
  · exact OMA.A307792.c2000_1187 n hn h4 hr h
  · exact OMA.A307792.c2000_1192 n hn h4 hr h
  · exact OMA.A307792.c2000_1202 n hn h4 hr h
  · exact OMA.A307792.c2000_1207 n hn h4 hr h
  · exact OMA.A307792.c2000_1212 n hn h4 hr h
  · exact OMA.A307792.c2000_1221 n hn h4 hr h
  · exact OMA.A307792.c2000_1232 n hn h4 hr h
  · exact OMA.A307792.c2000_1266 n hn h4 hr h
  · exact OMA.A307792.c2000_1268 n hn h4 hr h
  · exact OMA.A307792.c2000_1286 n hn h4 hr h
  · exact OMA.A307792.c2000_1293 n hn h4 hr h
  · exact OMA.A307792.c2000_1308 n hn h4 hr h
  · exact OMA.A307792.c2000_1311 n hn h4 hr h
  · exact OMA.A307792.c2000_1316 n hn h4 hr h
  · exact OMA.A307792.c2000_1346 n hn h4 hr h
  · exact OMA.A307792.c2000_1356 n hn h4 hr h
  · exact OMA.A307792.c2000_1363 n hn h4 hr h
  · exact OMA.A307792.c2000_1367 n hn h4 hr h
  · exact OMA.A307792.c2000_1383 n hn h4 hr h
  · exact OMA.A307792.c2000_1387 n hn h4 hr h
  · exact OMA.A307792.c2000_1392 n hn h4 hr h
  · exact OMA.A307792.c2000_1402 n hn h4 hr h
  · exact OMA.A307792.c2000_1407 n hn h4 hr h
  · exact OMA.A307792.c2000_1412 n hn h4 hr h
  · exact OMA.A307792.c2000_1418 n hn h4 hr h
  · exact OMA.A307792.c2000_1431 n hn h4 hr h
  · exact OMA.A307792.c2000_1432 n hn h4 hr h
  · exact OMA.A307792.c2000_1448 n hn h4 hr h
  · exact OMA.A307792.c2000_1476 n hn h4 hr h
  · exact OMA.A307792.c2000_1523 n hn h4 hr h
  · exact OMA.A307792.c2000_1551 n hn h4 hr h
  · exact OMA.A307792.c2000_1567 n hn h4 hr h
  · exact OMA.A307792.c2000_1568 n hn h4 hr h
  · exact OMA.A307792.c2000_1581 n hn h4 hr h
  · exact OMA.A307792.c2000_1587 n hn h4 hr h
  · exact OMA.A307792.c2000_1592 n hn h4 hr h
  · exact OMA.A307792.c2000_1602 n hn h4 hr h
  · exact OMA.A307792.c2000_1607 n hn h4 hr h
  · exact OMA.A307792.c2000_1612 n hn h4 hr h
  · exact OMA.A307792.c2000_1616 n hn h4 hr h
  · exact OMA.A307792.c2000_1632 n hn h4 hr h
  · exact OMA.A307792.c2000_1636 n hn h4 hr h
  · exact OMA.A307792.c2000_1643 n hn h4 hr h
  · exact OMA.A307792.c2000_1653 n hn h4 hr h
  · exact OMA.A307792.c2000_1683 n hn h4 hr h
  · exact OMA.A307792.c2000_1688 n hn h4 hr h
  · exact OMA.A307792.c2000_1691 n hn h4 hr h
  · exact OMA.A307792.c2000_1706 n hn h4 hr h
  · exact OMA.A307792.c2000_1713 n hn h4 hr h
  · exact OMA.A307792.c2000_1731 n hn h4 hr h
  · exact OMA.A307792.c2000_1733 n hn h4 hr h
  · exact OMA.A307792.c2000_1767 n hn h4 hr h
  · exact OMA.A307792.c2000_1778 n hn h4 hr h
  · exact OMA.A307792.c2000_1787 n hn h4 hr h
  · exact OMA.A307792.c2000_1792 n hn h4 hr h
  · exact OMA.A307792.c2000_1802 n hn h4 hr h
  · exact OMA.A307792.c2000_1807 n hn h4 hr h
  · exact OMA.A307792.c2000_1812 n hn h4 hr h
  · exact OMA.A307792.c2000_1823 n hn h4 hr h
  · exact OMA.A307792.c2000_1832 n hn h4 hr h
  · exact OMA.A307792.c2000_1838 n hn h4 hr h
  · exact OMA.A307792.c2000_1841 n hn h4 hr h
  · exact OMA.A307792.c2000_1851 n hn h4 hr h
  · exact OMA.A307792.c2000_1858 n hn h4 hr h
  · exact OMA.A307792.c2000_1861 n hn h4 hr h
  · exact OMA.A307792.c2000_1881 n hn h4 hr h
  · exact OMA.A307792.c2000_1921 n hn h4 hr h
  · exact OMA.A307792.c2000_1936 n hn h4 hr h
  · exact OMA.A307792.c2000_1943 n hn h4 hr h
  · exact OMA.A307792.c2000_1953 n hn h4 hr h
  · exact OMA.A307792.c2000_1966 n hn h4 hr h
  · exact OMA.A307792.c2000_1967 n hn h4 hr h
  · exact OMA.A307792.c2000_1986 n hn h4 hr h
  · exact OMA.A307792.c2000_1987 n hn h4 hr h
  · exact OMA.A307792.c2000_1988 n hn h4 hr h
  · exact OMA.A307792.c2000_1991 n hn h4 hr h
  · exact OMA.A307792.c2000_1992 n hn h4 hr h
  · exact OMA.A307792.c2000_1993 n hn h4 hr h
