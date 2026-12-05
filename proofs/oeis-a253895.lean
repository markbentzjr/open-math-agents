import OMAStatements.S_oeis_a253895
import Mathlib

namespace OMA.S_oeis_a253895
open PowerSeries

lemma b_closed (n : ℕ) : b (n + 10) = 4 * (n + 10) - 6 - (if (n + 10) % 4 = 0 ∨ (n + 10) % 4 = 1 then 1 else 0) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have e : b (k + 1 + 10) = b (k + 10) + d (k + 11) := rfl
    rw [e, ih]
    have : d (k + 11) = if (k + 11) % 4 = 0 then 3 else if (k + 11) % 4 = 1 then 4 else if (k + 11) % 4 = 2 then 5 else 4 := by
      unfold d; split_ifs <;> first | omega | rfl
    rw [this]
    split_ifs <;> omega

lemma a_closed (n : ℕ) : 4 * (a (n + 9) : ℤ) = 8 * ((n : ℤ) + 9) ^ 2 - 18 * ((n : ℤ) + 9) - 4 +
    (if (n + 10) % 4 = 0 then 2 else if (n + 10) % 4 = 2 then -2 else 0) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have e : a (k + 1 + 9) = a (k + 9) + b (k + 10) := rfl
    rw [e]
    have hb := b_closed k
    push_cast
    have hb' : (b (k + 10) : ℤ) = 4 * ((k : ℤ) + 10) - 6 - (if (k + 10) % 4 = 0 ∨ (k + 10) % 4 = 1 then 1 else 0) := by
      rw [hb]; split_ifs <;> push_cast <;> omega
    have : 4 * ((a (k + 9) : ℤ) + b (k + 10)) = 4 * a (k + 9) + 4 * b (k + 10) := by ring
    rw [this, ih, hb']
    have h2 : 8 * (((k : ℤ) + 1) + 9) ^ 2 = 8 * ((k : ℤ) + 9) ^ 2 + 16 * ((k : ℤ) + 9) + 8 := by ring
    rw [h2]
    have hk : (k + 1 + 10) % 4 = ((k + 10) % 4 + 1) % 4 := by omega
    rw [hk]
    have : (k + 10) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : (k + 10) % 4 = 0 ∨ (k + 10) % 4 = 1 ∨ (k + 10) % 4 = 2 ∨ (k + 10) % 4 = 3) with h | h | h | h <;>
      simp [h] <;> push_cast <;> omega

lemma a_cl2 (n : ℕ) (hn : 9 ≤ n) : 4 * (a n : ℤ) = 8 * (n : ℤ) ^ 2 - 18 * n - 4 +
    (if (n + 1) % 4 = 0 then 2 else if (n + 1) % 4 = 2 then -2 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have := a_closed m
  rw [this]
  have h : (m + 9 + 1) % 4 = (m + 10) % 4 := rfl
  rw [h]; push_cast; ring

lemma recm (m : ℕ) :
    (a (m + 9) : ℤ) - 3 * a (m + 10) + 4 * a (m + 11) - 4 * a (m + 12) + 3 * a (m + 13) - a (m + 14) = 0 := by
  have h0 : 4 * (a (m + 9) : ℤ) = _ := a_closed m
  have h1 : 4 * (a (m + 10) : ℤ) = _ := a_closed (m + 1)
  have h2 : 4 * (a (m + 11) : ℤ) = _ := a_closed (m + 2)
  have h3 : 4 * (a (m + 12) : ℤ) = _ := a_closed (m + 3)
  have h4 : 4 * (a (m + 13) : ℤ) = _ := a_closed (m + 4)
  have h5 : 4 * (a (m + 14) : ℤ) = _ := a_closed (m + 5)
  have c1 : (m + 1 + 10) % 4 = (m + 11) % 4 := rfl
  have c2 : (m + 2 + 10) % 4 = (m + 12) % 4 := rfl
  have c3 : (m + 3 + 10) % 4 = (m + 13) % 4 := rfl
  have c4 : (m + 4 + 10) % 4 = (m + 14) % 4 := rfl
  have c5 : (m + 5 + 10) % 4 = (m + 15) % 4 := rfl
  rw [c1] at h1; rw [c2] at h2; rw [c3] at h3; rw [c4] at h4; rw [c5] at h5
  push_cast at h0 h1 h2 h3 h4 h5
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
  · have e0 : (m + 10) % 4 = 2 := by omega
    have e1 : (m + 11) % 4 = 3 := by omega
    have e2 : (m + 12) % 4 = 0 := by omega
    have e3 : (m + 13) % 4 = 1 := by omega
    have e4 : (m + 14) % 4 = 2 := by omega
    have e5 : (m + 15) % 4 = 3 := by omega
    simp only [e0, e1, e2, e3, e4, e5] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    linarith
  · have e0 : (m + 10) % 4 = 3 := by omega
    have e1 : (m + 11) % 4 = 0 := by omega
    have e2 : (m + 12) % 4 = 1 := by omega
    have e3 : (m + 13) % 4 = 2 := by omega
    have e4 : (m + 14) % 4 = 3 := by omega
    have e5 : (m + 15) % 4 = 0 := by omega
    simp only [e0, e1, e2, e3, e4, e5] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    linarith
  · have e0 : (m + 10) % 4 = 0 := by omega
    have e1 : (m + 11) % 4 = 1 := by omega
    have e2 : (m + 12) % 4 = 2 := by omega
    have e3 : (m + 13) % 4 = 3 := by omega
    have e4 : (m + 14) % 4 = 0 := by omega
    have e5 : (m + 15) % 4 = 1 := by omega
    simp only [e0, e1, e2, e3, e4, e5] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    linarith
  · have e0 : (m + 10) % 4 = 1 := by omega
    have e1 : (m + 11) % 4 = 2 := by omega
    have e2 : (m + 12) % 4 = 3 := by omega
    have e3 : (m + 13) % 4 = 0 := by omega
    have e4 : (m + 14) % 4 = 1 := by omega
    have e5 : (m + 15) % 4 = 2 := by omega
    simp only [e0, e1, e2, e3, e4, e5] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    linarith

lemma cI' (k r : ℕ) (hr : r < 4) : (-Complex.I * (-Complex.I) ^ (4 * k + r) + Complex.I * Complex.I ^ (4 * k + r) : ℂ) =
    if (r + 1) % 4 = 0 then 2 else if (r + 1) % 4 = 2 then -2 else 0 := by
  have h4 : Complex.I ^ 4 = 1 := by simp [pow_succ]
  have h4' : (-Complex.I) ^ 4 = 1 := by simp [pow_succ]
  rw [pow_add, pow_add, pow_mul, pow_mul, h4, h4']
  interval_cases r <;> simp [pow_succ] <;> norm_num

lemma cI (n : ℕ) : (-Complex.I * (-Complex.I) ^ n + Complex.I * Complex.I ^ n : ℂ) =
    if (n + 1) % 4 = 0 then 2 else if (n + 1) % 4 = 2 then -2 else 0 := by
  have h := cI' (n / 4) (n % 4) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at h
  rw [h]
  have : (n % 4 + 1) % 4 = (n + 1) % 4 := by omega
  rw [this]

lemma part1 (n : ℕ) (hn : 8 < n) : (a n : ℂ) = (-4 - Complex.I * (-Complex.I) ^ n + Complex.I * Complex.I ^ n -
      18 * (n : ℂ) + 8 * (n : ℂ) ^ 2) / 4 := by
  have h := a_cl2 n (by omega)
  have hc := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at hc
  have h2 := cI n
  linear_combination hc / 4 - h2 / 4

lemma part2 : mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) := by
  have e1 : ((X - 1) ^ 3 * (X ^ 2 + 1) : PowerSeries ℤ) = X ^ 5 - 3 * X ^ 4 + 4 * X ^ 3 - 4 * X ^ 2 + 3 * X - 1 := by ring
  have e2 : (-X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) : PowerSeries ℤ)
      = -X ^ 13 + 2 * X ^ 11 + X ^ 9 - 2 * X ^ 7 - 2 * X ^ 6 - 2 * X ^ 5 - X ^ 4 - 2 * X ^ 3 - X := by ring
  rw [e1, e2]
  ext n
  have lhs : coeff n (mk (fun n => (a n : ℤ)) * (X ^ 5 - 3 * X ^ 4 + 4 * X ^ 3 - 4 * X ^ 2 + 3 * X - 1 : PowerSeries ℤ)) =
      (if 5 ≤ n then (a (n - 5) : ℤ) else 0) - 3 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0)
      + 4 * (if 3 ≤ n then (a (n - 3) : ℤ) else 0) - 4 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0)
      + 3 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) - a n := by
    have : (mk (fun n => (a n : ℤ)) * (X ^ 5 - 3 * X ^ 4 + 4 * X ^ 3 - 4 * X ^ 2 + 3 * X - 1 : PowerSeries ℤ)) =
      mk (fun n => (a n : ℤ)) * X ^ 5 - 3 * (mk (fun n => (a n : ℤ)) * X ^ 4) + 4 * (mk (fun n => (a n : ℤ)) * X ^ 3)
      - 4 * (mk (fun n => (a n : ℤ)) * X ^ 2) + 3 * (mk (fun n => (a n : ℤ)) * X ^ 1) - mk (fun n => (a n : ℤ)) := by ring
    rw [this]
    simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk]
    have c3 : ∀ p : PowerSeries ℤ, coeff n (3 * p) = 3 * coeff n p := fun p => by
      rw [show (3 : PowerSeries ℤ) = C 3 from (map_ofNat C 3).symm, coeff_C_mul]
    have c4 : ∀ p : PowerSeries ℤ, coeff n (4 * p) = 4 * coeff n p := fun p => by
      rw [show (4 : PowerSeries ℤ) = C 4 from (map_ofNat C 4).symm, coeff_C_mul]
    rw [c3, c3, c4, c4]
    simp only [coeff_mul_X_pow', coeff_mk]
  rw [lhs]
  have c2 : ∀ (n : ℕ) (p : PowerSeries ℤ), coeff n (2 * p) = 2 * coeff n p := fun n p => by
    rw [show (2 : PowerSeries ℤ) = C 2 from (map_ofNat C 2).symm, coeff_C_mul]
  by_cases hn : 14 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have hr : coeff (m + 14) (-X ^ 13 + 2 * X ^ 11 + X ^ 9 - 2 * X ^ 7 - 2 * X ^ 6 - 2 * X ^ 5 - X ^ 4 - 2 * X ^ 3 - X : PowerSeries ℤ) = 0 := by
      simp only [map_sub, map_add, map_neg, c2, coeff_X_pow, coeff_X]
      simp
    rw [hr]
    have := recm m
    have e5 : m + 14 - 5 = m + 9 := by omega
    have e4 : m + 14 - 4 = m + 10 := by omega
    have e3 : m + 14 - 3 = m + 11 := by omega
    have e2' : m + 14 - 2 = m + 12 := by omega
    have e1' : m + 14 - 1 = m + 13 := by omega
    rw [if_pos (by omega : 5 ≤ m + 14), if_pos (by omega : 4 ≤ m + 14),
      if_pos (by omega : 3 ≤ m + 14), if_pos (by omega : 2 ≤ m + 14), if_pos (by omega : 1 ≤ m + 14), e5, e4, e3, e2', e1']
    linarith
  · push Not at hn
    interval_cases n <;>
      simp [coeff_X_pow, coeff_X, c2, a, b, d]

end OMA.S_oeis_a253895

theorem OMA.solution : type_of% @OMA.S_oeis_a253895.main :=
  ⟨fun n hn => OMA.S_oeis_a253895.part1 n hn, OMA.S_oeis_a253895.part2⟩
