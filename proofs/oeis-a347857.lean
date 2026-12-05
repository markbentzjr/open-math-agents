import OMAStatements.S_oeis_a347857
import Mathlib

namespace OMA.P_oeis_a347857

open Nat

lemma floor_even (m q : ℕ) :
    6 * m / q + 4 * m / q + 5 * m / q ≤ 12 * m / q + 3 * m / q := by
  have h3 : 3 * m / q = 60 * m / q / 20 := by
    rw [Nat.div_div_eq_div_mul, show 60 * m = 3 * m * 20 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h4 : 4 * m / q = 60 * m / q / 15 := by
    rw [Nat.div_div_eq_div_mul, show 60 * m = 4 * m * 15 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h5 : 5 * m / q = 60 * m / q / 12 := by
    rw [Nat.div_div_eq_div_mul, show 60 * m = 5 * m * 12 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h6 : 6 * m / q = 60 * m / q / 10 := by
    rw [Nat.div_div_eq_div_mul, show 60 * m = 6 * m * 10 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h12 : 12 * m / q = 60 * m / q / 5 := by
    rw [Nat.div_div_eq_div_mul, show 60 * m = 12 * m * 5 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [h3, h4, h5, h6, h12]
  generalize 60 * m / q = j
  have hr : j % 60 < 60 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 60 * (j / 60) + j % 60 := (Nat.div_add_mod j 60).symm
  generalize j % 60 = r at *
  generalize j / 60 = t at *
  subst hjd
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    3 * N / Q + 4 * N / Q + 10 * N / Q ≤ 12 * N / Q + 5 * N / Q := by
  have h3 : 3 * N / Q = 60 * N / Q / 20 := by
    rw [Nat.div_div_eq_div_mul, show 60 * N = 3 * N * 20 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h4 : 4 * N / Q = 60 * N / Q / 15 := by
    rw [Nat.div_div_eq_div_mul, show 60 * N = 4 * N * 15 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h5 : 5 * N / Q = 60 * N / Q / 12 := by
    rw [Nat.div_div_eq_div_mul, show 60 * N = 5 * N * 12 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h10 : 10 * N / Q = 60 * N / Q / 6 := by
    rw [Nat.div_div_eq_div_mul, show 60 * N = 10 * N * 6 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h12 : 12 * N / Q = 60 * N / Q / 5 := by
    rw [Nat.div_div_eq_div_mul, show 60 * N = 12 * N * 5 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [h3, h4, h5, h10, h12]
  generalize 60 * N / Q = j
  have hr : j % 60 < 60 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 60 * (j / 60) + j % 60 := (Nat.div_add_mod j 60).symm
  generalize j % 60 = r at *
  generalize j / 60 = t at *
  subst hjd
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (3 * k + 1) / q + (4 * k + 2) / q + (10 * k + 5) / q ≤ (12 * k + 6) / q + (5 * k + 2) / q := by
  have h3 : (3 * k + 1) / q = 3 * (2 * k + 1) / (2 * q) := by
    rw [show 3 * (2 * k + 1) = 2 * (3 * k + 1) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have h4 : (4 * k + 2) / q = 4 * (2 * k + 1) / (2 * q) := by
    rw [show 4 * (2 * k + 1) = 2 * (4 * k + 2) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h5 : (5 * k + 2) / q = 5 * (2 * k + 1) / (2 * q) := by
    rw [show 5 * (2 * k + 1) = 2 * (5 * k + 2) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have h10 : (10 * k + 5) / q = 10 * (2 * k + 1) / (2 * q) := by
    rw [show 10 * (2 * k + 1) = 2 * (10 * k + 5) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h12 : (12 * k + 6) / q = 12 * (2 * k + 1) / (2 * q) := by
    rw [show 12 * (2 * k + 1) = 2 * (12 * k + 6) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [h3, h4, h5, h10, h12]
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
    (6 * m)! * (4 * m)! * (5 * m)! ∣ (12 * m)! * (3 * m)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (12 * m + 1) hp (by omega),
      fact_val p _ (12 * m + 1) hp (by omega),
      fact_val p _ (12 * m + 1) hp (by omega),
      fact_val p _ (12 * m + 1) hp (by omega),
      fact_val p _ (12 * m + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (3 * k + 1)! * (4 * k + 2)! * (10 * k + 5)! ∣ (12 * k + 6)! * (5 * k + 2)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (12 * k + 7) hp (by omega),
      fact_val p _ (12 * k + 7) hp (by omega),
      fact_val p _ (12 * k + 7) hp (by omega),
      fact_val p _ (12 * k + 7) hp (by omega),
      fact_val p _ (12 * k + 7) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347857.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a347857.a
  have e0 : (6 * ((2 * m : ℕ) : ℝ) + 1) = ((12 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (3 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((3 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * ((2 * m : ℕ) : ℝ) + 1) = ((6 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (5 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((5 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((12 * m)! * (3 * m)! : ℕ) : ℝ)) =
      ((((6 * m)! * (4 * m)! * (5 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347857.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (4 * k + 2) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a347857.a
  have e0 : (6 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((12 * k + 6 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((3 * k + 1 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (3 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((6 * k + 3 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (5 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((5 * k + 2 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d3 : ((2 * (3 * k + 1) + 1 : ℕ)‼ : ℝ) =
      (((6 * k + 3)! : ℕ) : ℝ) / (2 ^ (3 * k + 1) * (((3 * k + 1)! : ℕ) : ℝ)) := by
    have h := odd_fact (3 * k + 1)
    have h2 : 2 * (3 * k + 1) + 1 = 6 * k + 3 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d5 : ((2 * (5 * k + 2) + 1 : ℕ)‼ : ℝ) =
      (((10 * k + 5)! : ℕ) : ℝ) / (2 ^ (5 * k + 2) * (((5 * k + 2)! : ℕ) : ℝ)) := by
    have h := odd_fact (5 * k + 2)
    have h2 : 2 * (5 * k + 2) + 1 = 10 * k + 5 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d3, d5]
  have hcr : (c : ℝ) = ((((12 * k + 6)! * (5 * k + 2)! : ℕ) : ℝ)) /
      ((((3 * k + 1)! * (4 * k + 2)! * (10 * k + 5)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a347857

theorem OMA.solution : type_of% @OMA.S_oeis_a347857.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a347857.a_even m
  · exact OMA.P_oeis_a347857.a_odd m
