import OMAStatements.S_oeis_a364183
import Mathlib

namespace OMA.P_oeis_a364183

open Nat

lemma floor_aux (m q c d : ℕ) (h : c * d = 168) : c * m / q = 168 * m / q / d := by
  rw [Nat.div_div_eq_div_mul, ← h, show c * d * m = c * m * d by ring,
    Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))]

lemma floor_even (m q : ℕ) :
    12 * m / q + 8 * m / q + 7 * m / q + 2 * m / q ≤ 24 * m / q + 4 * m / q + m / q := by
  rw [floor_aux m q 12 14 rfl, floor_aux m q 8 21 rfl, floor_aux m q 7 24 rfl,
    floor_aux m q 2 84 rfl, floor_aux m q 24 7 rfl, floor_aux m q 4 42 rfl,
    show m / q = 168 * m / q / 168 by simpa using floor_aux m q 1 168 rfl]
  generalize 168 * m / q = j
  have hr : j % 168 < 168 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 168 * (j / 168) + j % 168 := (Nat.div_add_mod j 168).symm
  generalize j % 168 = r at *
  generalize j / 168 = t at *
  subst hjd
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    N / Q + 12 * N / Q + 8 * N / Q + 14 * N / Q ≤ 24 * N / Q + 4 * N / Q + 7 * N / Q := by
  rw [floor_aux N Q 12 14 rfl, floor_aux N Q 8 21 rfl, floor_aux N Q 14 12 rfl,
    floor_aux N Q 24 7 rfl, floor_aux N Q 4 42 rfl, floor_aux N Q 7 24 rfl,
    show N / Q = 168 * N / Q / 168 by simpa using floor_aux N Q 1 168 rfl]
  generalize 168 * N / Q = j
  have hr : j % 168 < 168 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 168 * (j / 168) + j % 168 := (Nat.div_add_mod j 168).symm
  generalize j % 168 = r at *
  generalize j / 168 = t at *
  subst hjd
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (k) / q + (12 * k + 6) / q + (8 * k + 4) / q + (14 * k + 7) / q ≤ (24 * k + 12) / q + (4 * k + 2) / q + (7 * k + 3) / q := by
  have h1 : (k) / q = (2 * k + 1) / (2 * q) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have h4 : (4 * k + 2) / q = 4 * (2 * k + 1) / (2 * q) := by
    rw [show 4 * (2 * k + 1) = 2 * (4 * k + 2) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h7 : (7 * k + 3) / q = 7 * (2 * k + 1) / (2 * q) := by
    rw [show 7 * (2 * k + 1) = 2 * (7 * k + 3) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have h8 : (8 * k + 4) / q = 8 * (2 * k + 1) / (2 * q) := by
    rw [show 8 * (2 * k + 1) = 2 * (8 * k + 4) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h12 : (12 * k + 6) / q = 12 * (2 * k + 1) / (2 * q) := by
    rw [show 12 * (2 * k + 1) = 2 * (12 * k + 6) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h14 : (14 * k + 7) / q = 14 * (2 * k + 1) / (2 * q) := by
    rw [show 14 * (2 * k + 1) = 2 * (14 * k + 7) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h24 : (24 * k + 12) / q = 24 * (2 * k + 1) / (2 * q) := by
    rw [show 24 * (2 * k + 1) = 2 * (24 * k + 12) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [h1, h4, h7, h8, h12, h14, h24]
  exact floor_gen (2 * k + 1) (2 * q)

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fmul (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma dvd_even (m : ℕ) :
    (12 * m)! * (8 * m)! * (7 * m)! * (2 * m)! ∣ (24 * m)! * (4 * m)! * (m)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (k)! * (12 * k + 6)! * (8 * k + 4)! * (14 * k + 7)! ∣ (24 * k + 12)! * (4 * k + 2)! * (7 * k + 3)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364183.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364183.a
  have e0 : (12 * ((2 * m : ℕ) : ℝ) + 1) = ((24 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (((2 * m : ℕ) : ℝ) / 2 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (6 * ((2 * m : ℕ) : ℝ) + 1) = ((12 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (4 * ((2 * m : ℕ) : ℝ) + 1) = ((8 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e5 : (7 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((7 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e6 : (((2 * m : ℕ) : ℝ) + 1) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((24 * m)! * (4 * m)! * (m)! : ℕ) : ℝ)) =
      ((((12 * m)! * (8 * m)! * (7 * m)! * (2 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364183.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (12 * k + 6) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364183.a
  have e0 : (12 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((24 * k + 12 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e2 : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((k : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e3 : (6 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((12 * k + 6 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (4 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((8 * k + 4 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e5 : (7 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((7 * k + 3 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e6 : (((2 * k + 1 : ℕ) : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d1 : ((2 * (k) + 1 : ℕ)‼ : ℝ) =
      (((2 * k + 1)! : ℕ) : ℝ) / (2 ^ (k) * (((k)! : ℕ) : ℝ)) := by
    have h := odd_fact (k)
    have h2 : 2 * (k) + 1 = 2 * k + 1 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d7 : ((2 * (7 * k + 3) + 1 : ℕ)‼ : ℝ) =
      (((14 * k + 7)! : ℕ) : ℝ) / (2 ^ (7 * k + 3) * (((7 * k + 3)! : ℕ) : ℝ)) := by
    have h := odd_fact (7 * k + 3)
    have h2 : 2 * (7 * k + 3) + 1 = 14 * k + 7 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d1, d7]
  have hcr : (c : ℝ) = ((((24 * k + 12)! * (4 * k + 2)! * (7 * k + 3)! : ℕ) : ℝ)) /
      ((((k)! * (12 * k + 6)! * (8 * k + 4)! * (14 * k + 7)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a364183

theorem OMA.solution : type_of% @OMA.S_oeis_a364183.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a364183.a_even m
  · exact OMA.P_oeis_a364183.a_odd m
