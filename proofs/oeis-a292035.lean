import OMAStatements.S_oeis_a292035
import Mathlib

namespace OMA.P292035

open OMA.S_oeis_a292035

/-- Auxiliary integer sequence given by the conjectured recurrence. -/
def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 41
  | (n + 4) => 7 * u (n + 3) - 7 * u (n + 2) + 7 * u (n + 1) - u n

/-- Auxiliary real sequence: the bounded part, T(n) = 2 cos(n theta). -/
noncomputable def T (B : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => B
  | (n + 2) => B * T B (n + 1) - T B n

lemma u_zero : u 0 = 0 := rfl
lemma u_one : u 1 = 1 := rfl
lemma u_two : u 2 = 7 := rfl
lemma u_three : u 3 = 41 := rfl
lemma u_succ (n : ℕ) : u (n + 4) = 7 * u (n + 3) - 7 * u (n + 2) + 7 * u (n + 1) - u n := rfl

lemma T_zero (B : ℝ) : T B 0 = 2 := rfl
lemma T_one (B : ℝ) : T B 1 = B := rfl
lemma T_succ (B : ℝ) (n : ℕ) : T B (n + 2) = B * T B (n + 1) - T B n := rfl

lemma T_two (B : ℝ) : T B 2 = B * B - 2 := by
  have h : T B 2 = B * T B 1 - T B 0 := T_succ B 0
  rw [h, T_one, T_zero]

lemma T_three (B : ℝ) : T B 3 = B * (B * B - 2) - B := by
  have h : T B 3 = B * T B 2 - T B 1 := T_succ B 1
  rw [h, T_two, T_one]

lemma T_inv (B : ℝ) : ∀ n : ℕ,
    T B n ^ 2 - B * T B n * T B (n + 1) + T B (n + 1) ^ 2 = 4 - B ^ 2 := by
  intro n
  induction n with
  | zero =>
    have h1 : T B (0 + 1) = B := T_one B
    rw [h1, T_zero]
    ring
  | succ n ih =>
    have h2 : T B (n + 1 + 1) = B * T B (n + 1) - T B n := T_succ B n
    rw [h2]
    linear_combination ih

lemma T_sq (B : ℝ) (hB : B ^ 2 < 4) (n : ℕ) : T B n ^ 2 ≤ 4 := by
  have inv := T_inv B n
  have h : (4 - B ^ 2) * (4 - T B n ^ 2) = (2 * T B (n + 1) - B * T B n) ^ 2 := by
    linear_combination (-4) * inv
  by_contra hc
  have hc' : 4 < T B n ^ 2 := not_le.mp hc
  have h3 : (4 - B ^ 2) * (4 - T B n ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith [sq_nonneg (2 * T B (n + 1) - B * T B n)]

lemma pow4 (s x : ℝ) (hs : s ^ 2 = 29) (hx : x * ((7 + s) / 2 - x) = 1) (n : ℕ) :
    x ^ (n + 4) = 7 * x ^ (n + 3) - 7 * x ^ (n + 2) + 7 * x ^ (n + 1) - x ^ n := by
  linear_combination (-x ^ n * (x ^ 2 - (7 - s) / 2 * x + 1)) * hx + (x ^ (n + 2) / 4) * hs

lemma T4 (s : ℝ) (hs : s ^ 2 = 29) (n : ℕ) :
    T ((7 - s) / 2) (n + 4) = 7 * T ((7 - s) / 2) (n + 3) - 7 * T ((7 - s) / 2) (n + 2)
      + 7 * T ((7 - s) / 2) (n + 1) - T ((7 - s) / 2) n := by
  have e2 : T ((7 - s) / 2) (n + 4)
      = (7 - s) / 2 * T ((7 - s) / 2) (n + 3) - T ((7 - s) / 2) (n + 2) := T_succ _ (n + 2)
  have e1 : T ((7 - s) / 2) (n + 3)
      = (7 - s) / 2 * T ((7 - s) / 2) (n + 2) - T ((7 - s) / 2) (n + 1) := T_succ _ (n + 1)
  have e0 : T ((7 - s) / 2) (n + 2)
      = (7 - s) / 2 * T ((7 - s) / 2) (n + 1) - T ((7 - s) / 2) n := T_succ _ n
  linear_combination e2 - ((7 + s) / 2) * e1 + e0 + (T ((7 - s) / 2) (n + 2) / 4) * hs

lemma u_cast (n : ℕ) : ((u (n + 4) : ℤ) : ℝ)
    = 7 * (u (n + 3) : ℝ) - 7 * (u (n + 2) : ℝ) + 7 * (u (n + 1) : ℝ) - (u n : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (u_succ n)
  push_cast at h
  linarith

/-- The defect in the closed form s * u(n) = alpha^n + beta^n - T(n). -/
noncomputable def err (s x : ℝ) (n : ℕ) : ℝ :=
  s * (u n : ℝ) - (x ^ n + ((7 + s) / 2 - x) ^ n - T ((7 - s) / 2) n)

lemma err_zero (s x : ℝ) : err s x 0 = 0 := by
  unfold err
  rw [u_zero, T_zero, Int.cast_zero]
  ring

lemma err_one (s x : ℝ) : err s x 1 = 0 := by
  unfold err
  rw [u_one, T_one, Int.cast_one]
  ring

lemma err_two (s x : ℝ) (hx : x * ((7 + s) / 2 - x) = 1) : err s x 2 = 0 := by
  unfold err
  rw [u_two, T_two]
  push_cast
  linear_combination 2 * hx

lemma err_three (s x : ℝ) (hs : s ^ 2 = 29) (hx : x * ((7 + s) / 2 - x) = 1) :
    err s x 3 = 0 := by
  unfold err
  rw [u_three, T_three]
  push_cast
  linear_combination 3 * ((7 + s) / 2) * hx - (s / 4) * hs

lemma err_four (s x : ℝ) (hs : s ^ 2 = 29) (hx : x * ((7 + s) / 2 - x) = 1) (n : ℕ) :
    err s x (n + 4) = 7 * err s x (n + 3) - 7 * err s x (n + 2) + 7 * err s x (n + 1)
      - err s x n := by
  have hy : ((7 + s) / 2 - x) * ((7 + s) / 2 - ((7 + s) / 2 - x)) = 1 := by
    linear_combination hx
  have h1 := pow4 s x hs hx n
  have h2 := pow4 s ((7 + s) / 2 - x) hs hy n
  have h3 := T4 s hs n
  have h4 := u_cast n
  unfold err
  linear_combination s * h4 - h1 - h2 + h3

lemma rel (s x : ℝ) (hs : s ^ 2 = 29) (hx : x * ((7 + s) / 2 - x) = 1) : ∀ n : ℕ,
    err s x n = 0 ∧ err s x (n + 1) = 0 ∧ err s x (n + 2) = 0 ∧ err s x (n + 3) = 0 := by
  intro n
  induction n with
  | zero => exact ⟨err_zero s x, err_one s x, err_two s x hx, err_three s x hs hx⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have h := err_four s x hs hx n
    have h4 : err s x (n + 4) = 0 := by linarith
    exact ⟨h1, h2, h3, h4⟩

lemma small (s y : ℝ) (hs : 0 < s) (h1 : -(s / 2) < s * y) (h2 : s * y < s / 2) :
    |y| < 1 / 2 := by
  rw [abs_lt]
  constructor
  · by_contra h
    have h' : y ≤ -(1 / 2) := not_lt.mp h
    have h3 := mul_le_mul_of_nonneg_left h' hs.le
    linarith
  · by_contra h
    have h' : 1 / 2 ≤ y := not_lt.mp h
    have h3 := mul_le_mul_of_nonneg_left h' hs.le
    linarith

lemma bound2 (s x : ℝ) (hs : s ^ 2 = 29) (hs0 : 0 ≤ s) (hx : x * ((7 + s) / 2 - x) = 1)
    (hx3 : 3 ≤ x) (n : ℕ) : |1 / s * x ^ n - (u n : ℝ)| < 1 / 2 := by
  have hs5 : 5 < s := by nlinarith
  have hs6 : s < 6 := by nlinarith
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0] at hs5
    linarith
  have hy0 : 0 < (7 + s) / 2 - x := by
    by_contra h
    have h' : (7 + s) / 2 - x ≤ 0 := not_lt.mp h
    have h2 := mul_nonneg (show (0 : ℝ) ≤ x by linarith)
      (show (0 : ℝ) ≤ -((7 + s) / 2 - x) by linarith)
    nlinarith
  have hy3 : (7 + s) / 2 - x ≤ 1 / 3 := by
    have h2 := mul_le_mul_of_nonneg_left hx3 hy0.le
    nlinarith
  have hrel := (rel s x hs hx n).1
  unfold err at hrel
  have hB0 : 0 < (7 - s) / 2 := by linarith
  have hB1 : (7 - s) / 2 < 1 := by linarith
  have hB : ((7 - s) / 2) ^ 2 < 4 := by nlinarith [mul_pos hB0 (sub_pos.mpr hB1)]
  have hT := T_sq ((7 - s) / 2) hB n
  have hT1 : T ((7 - s) / 2) n ≤ 2 := by nlinarith
  have hT2 : -2 ≤ T ((7 - s) / 2) n := by nlinarith
  have hcancel : s * (1 / s * x ^ n) = x ^ n := by
    rw [← mul_assoc, mul_one_div_cancel hsne, one_mul]
  have hsx : s * (1 / s * x ^ n - (u n : ℝ))
      = T ((7 - s) / 2) n - ((7 + s) / 2 - x) ^ n := by
    linear_combination hcancel - hrel
  have hyn : 0 < ((7 + s) / 2 - x) ^ n := pow_pos hy0 n
  apply small s _ (by linarith)
  · rw [hsx]
    rcases n with _ | m
    · rw [T_zero, pow_zero]
      linarith
    · have h1 : ((7 + s) / 2 - x) ^ m ≤ 1 := pow_le_one₀ hy0.le (by linarith)
      have h2 : ((7 + s) / 2 - x) ^ (m + 1) ≤ 1 / 3 := by
        rw [pow_succ]
        have h3 := mul_le_mul_of_nonneg_right h1 hy0.le
        linarith
      linarith
  · rw [hsx]
    linarith

lemma alg (s r w : ℝ) (hs : s ^ 2 = 29) (hr : r ^ 2 = 2) (hw : w ^ 2 = 7 * (7 + s - 2) - 4) :
    (7 + s + r * w) / 4 * ((7 + s) / 2 - (7 + s + r * w) / 4) = 1 := by
  linear_combination (1 / 16) * hs - (w ^ 2 / 16) * hr - (1 / 8) * hw

lemma lam_seven : lam 7 = 1 / Real.sqrt 29 := by
  have h29 : ((7 : ℝ) - 4) * 7 + 8 = 29 := by norm_num
  unfold lam
  rw [h29]

lemma alpha_seven : alpha 7
    = (7 + Real.sqrt 29 + Real.sqrt 2 * Real.sqrt (7 * (7 + Real.sqrt 29 - 2) - 4)) / 4 := by
  have h29 : ((7 : ℝ) - 4) * 7 + 8 = 29 := by norm_num
  unfold alpha
  rw [h29]

lemma bound (n : ℕ) : |lam 7 * alpha 7 ^ n - (u n : ℝ)| < 1 / 2 := by
  rw [lam_seven, alpha_seven]
  have hs0 : (0 : ℝ) ≤ Real.sqrt 29 := Real.sqrt_nonneg _
  have hs : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw : Real.sqrt (7 * (7 + Real.sqrt 29 - 2) - 4) ^ 2
      = 7 * (7 + Real.sqrt 29 - 2) - 4 := Real.sq_sqrt (by linarith)
  have hab := alg _ _ _ hs hr hw
  have h5 : (5 : ℝ) < Real.sqrt 29 := by nlinarith
  have hrw := mul_nonneg (Real.sqrt_nonneg 2)
    (Real.sqrt_nonneg (7 * (7 + Real.sqrt 29 - 2) - 4))
  have h3 : (3 : ℝ) ≤
      (7 + Real.sqrt 29 + Real.sqrt 2 * Real.sqrt (7 * (7 + Real.sqrt 29 - 2) - 4)) / 4 := by
    linarith
  exact bound2 _ _ hs hs0 hab h3 n

lemma a_eq_u (k : ℕ) : a k = u k := by
  unfold a
  have h := bound k
  rw [abs_lt] at h
  rw [round_eq, Int.floor_eq_iff]
  constructor
  · linarith [h.1]
  · linarith [h.2]

end OMA.P292035

open OMA.S_oeis_a292035 OMA.P292035 in
theorem OMA.solution : type_of% @OMA.S_oeis_a292035.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  have e4 : k + 4 - 4 = k := by omega
  rw [e1, e2, e3, e4]
  have h := u_succ k
  have h4 := a_eq_u (k + 4)
  have h3 := a_eq_u (k + 3)
  have h2 := a_eq_u (k + 2)
  have h1 := a_eq_u (k + 1)
  have h0 := a_eq_u k
  linarith
