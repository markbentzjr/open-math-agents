import OMAReductions.R_oeis_a307792_R1_H2_R1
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

lemma OMA.A307792.core (n X p d : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hpos : 0 < X / 10 ^ p)
    (hd : X / 10 ^ p % 10 = d) (hdv : d = 0 ∨ d = 4 ∨ d = 8)
    (h : (Nat.digits 10 X).prod = n) : False := by
  have hmem := OMA.A307792.digit p X hpos
  rw [hd] at hmem
  have hdvd : d ∣ (Nat.digits 10 X).prod := List.dvd_prod hmem
  rw [h] at hdvd
  rcases hdv with rfl | rfl | rfl
  · rw [zero_dvd_iff] at hdvd; omega
  · exact h4 hdvd
  · exact h4 (dvd_trans (by norm_num) hdvd)

lemma OMA.A307792.facts (i : Fin 2) (u v w : ℕ) :
    0 < 2^i.val * 3^u * 5^(v+1) * 7^w ∧ ¬ 4 ∣ 2^i.val * 3^u * 5^(v+1) * 7^w := by
  have ho : Odd (3^u * 5^(v+1) * 7^w) :=
    ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
  obtain ⟨k, hk⟩ := ho
  have e : 2^i.val * 3^u * 5^(v+1) * 7^w = 2^i.val * (2 * k + 1) := by rw [← hk]; ring
  rw [e]
  have hi := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h0 <;> rw [h0] <;> constructor <;> norm_num <;> omega


lemma OMA.A307792.c2000_30 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 30)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 30 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 61 * q) + 930 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 61 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_45 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 45)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 45 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 91 * q) + 2070 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 91 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_90 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 90)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 90 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 181 * q) + 8190 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 181 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_125 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 125)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 125 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 251 * q) + 15750 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 251 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_225 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 225)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 225 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 451 * q) + 50850 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 451 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_350 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 350)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 350 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 701 * q) + 122850 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 701 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_450 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 450)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 450 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 901 * q) + 202950 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 901 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_485 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 485)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 485 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 971 * q) + 235710 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 971 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_525 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 525)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 525 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1051 * q) + 276150 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1051 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_565 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 565)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 565 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1131 * q) + 319790 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1131 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_705 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 705)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 705 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1411 * q) + 497730 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1411 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_730 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 730)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 730 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1461 * q) + 533630 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1461 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_770 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 770)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 770 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1541 * q) + 593670 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1541 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_805 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 805)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 805 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1611 * q) + 648830 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1611 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_810 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 810)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 810 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1621 * q) + 656910 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1621 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_830 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 830)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 830 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1661 * q) + 689730 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1661 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_845 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 845)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 845 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1691 * q) + 714870 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1691 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_885 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 885)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 885 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1771 * q) + 784110 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1771 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_890 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 890)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 890 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1781 * q) + 792990 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1781 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_965 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 965)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 965 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 1931 * q) + 932190 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 1931 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1025 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1025)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1025 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2051 * q) + 1051650 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2051 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1105 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1105)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1105 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2211 * q) + 1222130 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2211 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1130 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1130)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1130 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2261 * q) + 1278030 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2261 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1150 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1150)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1150 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2301 * q) + 1323650 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2301 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1170 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1170)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1170 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2341 * q) + 1370070 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2341 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1230 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1230)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1230 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2461 * q) + 1514130 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2461 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1250 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1250)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1250 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2501 * q) + 1563750 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2501 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1325 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1325)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1325 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2651 * q) + 1756950 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2651 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1425 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1425)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1425 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 2851 * q) + 2032050 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 2851 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1550 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1550)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1550 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3101 * q) + 2404050 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3101 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1605 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1605)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1605 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3211 * q) + 2577630 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3211 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1610 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1610)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1610 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3221 * q) + 2593710 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3221 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1645 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1645)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1645 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3291 * q) + 2707670 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3291 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1650 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1650)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1650 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3301 * q) + 2724150 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3301 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1685 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1685)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1685 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3371 * q) + 2840910 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3371 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1690 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1690)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1690 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3381 * q) + 2857790 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3381 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 8 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1765 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1765)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1765 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3531 * q) + 3116990 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3531 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1905 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1905)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1905 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3811 * q) + 3630930 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3811 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1930 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1930)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1930 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3861 * q) + 3726830 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3861 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

lemma OMA.A307792.c2000_1970 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hr : n % 2000 = 1970)
    (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2000 * q + 1970 := ⟨n / 2000, by omega⟩
  have e : n * (n + 1) = 2000 * (2000 * q * q + 3941 * q) + 3882870 := by rw [hq]; ring
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  generalize 2000 * q * q + 3941 * q = Q at e
  rw [e] at h2
  exact OMA.A307792.core n X 2 4 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a307792_R1_H2_R1.H3 := by
  intro i u v w n hr h
  obtain ⟨hn, h4⟩ := OMA.A307792.facts i u v w
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.A307792.c2000_30 n hn h4 hr h
  · exact OMA.A307792.c2000_45 n hn h4 hr h
  · exact OMA.A307792.c2000_90 n hn h4 hr h
  · exact OMA.A307792.c2000_125 n hn h4 hr h
  · exact OMA.A307792.c2000_225 n hn h4 hr h
  · exact OMA.A307792.c2000_350 n hn h4 hr h
  · exact OMA.A307792.c2000_450 n hn h4 hr h
  · exact OMA.A307792.c2000_485 n hn h4 hr h
  · exact OMA.A307792.c2000_525 n hn h4 hr h
  · exact OMA.A307792.c2000_565 n hn h4 hr h
  · exact OMA.A307792.c2000_705 n hn h4 hr h
  · exact OMA.A307792.c2000_730 n hn h4 hr h
  · exact OMA.A307792.c2000_770 n hn h4 hr h
  · exact OMA.A307792.c2000_805 n hn h4 hr h
  · exact OMA.A307792.c2000_810 n hn h4 hr h
  · exact OMA.A307792.c2000_830 n hn h4 hr h
  · exact OMA.A307792.c2000_845 n hn h4 hr h
  · exact OMA.A307792.c2000_885 n hn h4 hr h
  · exact OMA.A307792.c2000_890 n hn h4 hr h
  · exact OMA.A307792.c2000_965 n hn h4 hr h
  · exact OMA.A307792.c2000_1025 n hn h4 hr h
  · exact OMA.A307792.c2000_1105 n hn h4 hr h
  · exact OMA.A307792.c2000_1130 n hn h4 hr h
  · exact OMA.A307792.c2000_1150 n hn h4 hr h
  · exact OMA.A307792.c2000_1170 n hn h4 hr h
  · exact OMA.A307792.c2000_1230 n hn h4 hr h
  · exact OMA.A307792.c2000_1250 n hn h4 hr h
  · exact OMA.A307792.c2000_1325 n hn h4 hr h
  · exact OMA.A307792.c2000_1425 n hn h4 hr h
  · exact OMA.A307792.c2000_1550 n hn h4 hr h
  · exact OMA.A307792.c2000_1605 n hn h4 hr h
  · exact OMA.A307792.c2000_1610 n hn h4 hr h
  · exact OMA.A307792.c2000_1645 n hn h4 hr h
  · exact OMA.A307792.c2000_1650 n hn h4 hr h
  · exact OMA.A307792.c2000_1685 n hn h4 hr h
  · exact OMA.A307792.c2000_1690 n hn h4 hr h
  · exact OMA.A307792.c2000_1765 n hn h4 hr h
  · exact OMA.A307792.c2000_1905 n hn h4 hr h
  · exact OMA.A307792.c2000_1930 n hn h4 hr h
  · exact OMA.A307792.c2000_1970 n hn h4 hr h
