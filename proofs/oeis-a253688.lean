import OMAStatements.S_oeis_a253688

/-! Credit: @unserus

For n >= 8 the increment is d(n) = 6 - (-1)^n, so 2 b(n) = 12 n - 25 - (-1)^n for n >= 7 and, by
induction from a(6) = 64, 4 a(n) = 53 - (-1)^n - 38 n + 12 n^2 for n > 5. The recurrence follows
from the closed form, and the generating function coefficientwise (first ten terms computed). -/

namespace OMAA253688Helpers
open OMA.S_oeis_a253688 PowerSeries

theorem d_big (n : ℕ) (h : 8 ≤ n) : (d n : ℤ) = 6 - (-1 : ℤ) ^ n := by
  have e : d n = if n % 2 = 0 then 5 else 7 := by
    unfold d
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  rw [e]
  rcases Nat.even_or_odd n with hn | hn
  · rw [if_pos (Nat.even_iff.mp hn), hn.neg_one_pow]; norm_num
  · rw [if_neg (by have := Nat.odd_iff.mp hn; omega), hn.neg_one_pow]; norm_num

theorem b_closed (m : ℕ) : 2 * (b (m + 7) : ℤ) = 12 * ((m + 7 : ℕ) : ℤ) - 25 - (-1 : ℤ) ^ (m + 7) := by
  induction m with
  | zero => norm_num [b, d]
  | succ m ih =>
    have hb : b (m + 1 + 7) = b (m + 7) + d (m + 1 + 7) := by
      rw [show m + 1 + 7 = (m + 6) + 2 by ring]; rfl
    have hd := d_big (m + 1 + 7) (by omega)
    rw [hb]
    push_cast at ih hd ⊢
    rw [hd]
    linear_combination ih

theorem a_closed (m : ℕ) :
    4 * (a (m + 6) : ℤ) = 53 - (-1 : ℤ) ^ (m + 6) - 38 * ((m + 6 : ℕ) : ℤ) + 12 * ((m + 6 : ℕ) : ℤ) ^ 2 := by
  induction m with
  | zero => norm_num [a, b, d]
  | succ m ih =>
    have ha : a (m + 1 + 6) = a (m + 6) + b (m + 7) := by
      rw [show m + 1 + 6 = (m + 6) + 1 by ring]; rfl
    have hb := b_closed m
    rw [ha]
    push_cast at ih hb ⊢
    linear_combination ih + 2 * hb

theorem small : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 10 ∧ a 4 = 21 ∧ a 5 = 39 ∧ a 6 = 64 ∧
    a 7 = 94 ∧ a 8 = 129 ∧ a 9 = 171 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rec (m : ℕ) : (a (m + 10) : ℤ) = 2 * a (m + 9) - 2 * a (m + 7) + a (m + 6) := by
  have h10 := a_closed (m + 4)
  have h9 := a_closed (m + 3)
  have h7 := a_closed (m + 1)
  have h6 := a_closed m
  rw [show m + 4 + 6 = m + 10 by ring] at h10
  rw [show m + 3 + 6 = m + 9 by ring] at h9
  rw [show m + 1 + 6 = m + 7 by ring] at h7
  push_cast at h10 h9 h7 h6
  generalize (a (m + 10) : ℤ) = x10 at *
  generalize (a (m + 9) : ℤ) = x9 at *
  generalize (a (m + 7) : ℤ) = x7 at *
  generalize (a (m + 6) : ℤ) = x6 at *
  have h4 : 4 * (x10 - (2 * x9 - 2 * x7 + x6)) = 0 := by
    linear_combination h10 - 2 * h9 + 2 * h7 - h6
  have := (mul_eq_zero.mp h4).resolve_left (by norm_num)
  linarith

end OMAA253688Helpers

open OMAA253688Helpers OMA.S_oeis_a253688 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253688.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have := a_closed m
    push_cast at this ⊢
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    rw [show m + 10 - 1 = m + 9 by omega, show m + 10 - 3 = m + 7 by omega,
      show m + 10 - 4 = m + 6 by omega]
    exact rec m
  · have hL : (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1)) : ℤ⟦X⟧) =
        X ^ 4 * PowerSeries.mk (fun n => (a n : ℤ)) - C (2 : ℤ) * (X ^ 3 * PowerSeries.mk (fun n => (a n : ℤ)))
          + C (2 : ℤ) * (X ^ 1 * PowerSeries.mk (fun n => (a n : ℤ))) - PowerSeries.mk (fun n => (a n : ℤ)) := by
      simp only [map_ofNat]; ring
    have hR : (-(X * (2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 +
        2 * X ^ 2 + 2 * X + 1)) : ℤ⟦X⟧) =
        C (2 : ℤ) * X ^ 8 + C (2 : ℤ) * X ^ 7 - C (2 : ℤ) * X ^ 9 - C (2 : ℤ) * X ^ 6 - C (4 : ℤ) * X ^ 5
          - C (3 : ℤ) * X ^ 4 - C (2 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 2 - X ^ 1 := by
      simp only [map_ofNat]; ring
    rw [hL, hR]
    ext k
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    rcases Nat.lt_or_ge k 10 with hk | hk
    · obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := small
      interval_cases k <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 10 := ⟨k - 10, by omega⟩
      rw [if_pos (by omega : 4 ≤ m + 10), if_pos (by omega : 3 ≤ m + 10), if_pos (by omega : 1 ≤ m + 10),
        if_neg (by omega : ¬ m + 10 = 8), if_neg (by omega : ¬ m + 10 = 7),
        if_neg (by omega : ¬ m + 10 = 9), if_neg (by omega : ¬ m + 10 = 6),
        if_neg (by omega : ¬ m + 10 = 5), if_neg (by omega : ¬ m + 10 = 4),
        if_neg (by omega : ¬ m + 10 = 3), if_neg (by omega : ¬ m + 10 = 2),
        if_neg (by omega : ¬ m + 10 = 1),
        show m + 10 - 4 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega,
        show m + 10 - 1 = m + 9 by omega]
      have h := rec m
      generalize (a (m + 10) : ℤ) = x10 at *
      generalize (a (m + 9) : ℤ) = x9 at *
      generalize (a (m + 7) : ℤ) = x7 at *
      generalize (a (m + 6) : ℤ) = x6 at *
      linear_combination -h
