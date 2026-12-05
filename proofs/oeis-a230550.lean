import OMAStatements.S_oeis_a230550

/-! col n = n/2 (n >= 2) and row n = n/3, so for n >= 2,
a(n) = (n-1)^2 - 2((n/2)(n/3) + [gcd(n,6) = 1]) and a(n+6) - a(n) = 12n + 12 - 4(n/2) - 6(n/3).
The denominator is (1 - X^6)(1 - X^3)(1 - X^2); applying it kills the linear and floor terms
(omega), so all coefficients past x^12 vanish; the first 13 are computed. -/

namespace OMAA230550Helpers
open OMA.S_oeis_a230550 PowerSeries

theorem row_eq : ∀ n, row n = n / 3 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [row, ih]; split_ifs <;> omega

theorem col_eq (n : ℕ) (hn : 2 ≤ n) : col n = n / 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp only [col, ih]; split_ifs <;> omega

theorem a_eq (n : ℕ) (hn : 2 ≤ n) :
    a n = ((n : ℤ) - 1) * ((n : ℤ) - 1) -
      (((n / 2 : ℕ) : ℤ) * ((n / 3 : ℕ) : ℤ) + if n % 2 * (n % 3) ≠ 0 then 1 else 0) * 2 := by
  unfold a
  rw [if_neg (by omega), col_eq n hn, row_eq n]

theorem delta (n : ℕ) (hn : 2 ≤ n) :
    (a (n + 6) : ℚ) = a n + 12 * (n : ℚ) + 12 - 4 * ((n / 2 : ℕ) : ℚ) - 6 * ((n / 3 : ℕ) : ℚ) := by
  rw [a_eq (n + 6) (by omega), a_eq n hn, show (n + 6) / 2 = n / 2 + 3 by omega,
    show (n + 6) / 3 = n / 3 + 2 by omega, show (n + 6) % 2 = n % 2 by omega,
    show (n + 6) % 3 = n % 3 by omega]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
    Int.cast_ofNat, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem key (m : ℕ) :
    (a (m + 13) : ℚ) - a (m + 11) - a (m + 10) + a (m + 8) - a (m + 7) + a (m + 5) + a (m + 4)
      - a (m + 2) = 0 := by
  have d7 := delta (m + 7) (by omega)
  have d5 := delta (m + 5) (by omega)
  have d4 := delta (m + 4) (by omega)
  have d2 := delta (m + 2) (by omega)
  rw [show m + 7 + 6 = m + 13 by ring] at d7
  rw [show m + 5 + 6 = m + 11 by ring] at d5
  rw [show m + 4 + 6 = m + 10 by ring] at d4
  rw [show m + 2 + 6 = m + 8 by ring] at d2
  have f2 : (m + 7) / 2 + (m + 2) / 2 = (m + 5) / 2 + (m + 4) / 2 := by omega
  have f3 : (m + 7) / 3 + (m + 2) / 3 = (m + 5) / 3 + (m + 4) / 3 := by omega
  have g2 : (((m + 7) / 2 : ℕ) : ℚ) + (((m + 2) / 2 : ℕ) : ℚ) =
      (((m + 5) / 2 : ℕ) : ℚ) + (((m + 4) / 2 : ℕ) : ℚ) := by exact_mod_cast f2
  have g3 : (((m + 7) / 3 : ℕ) : ℚ) + (((m + 2) / 3 : ℕ) : ℚ) =
      (((m + 5) / 3 : ℕ) : ℚ) + (((m + 4) / 3 : ℕ) : ℚ) := by exact_mod_cast f3
  push_cast at d7 d5 d4 d2
  generalize (a (m + 13) : ℚ) = x13 at *
  generalize (a (m + 11) : ℚ) = x11 at *
  generalize (a (m + 10) : ℚ) = x10 at *
  generalize (a (m + 8) : ℚ) = x8 at *
  generalize (a (m + 7) : ℚ) = x7 at *
  generalize (a (m + 5) : ℚ) = x5 at *
  generalize (a (m + 4) : ℚ) = x4 at *
  generalize (a (m + 2) : ℚ) = x2 at *
  linear_combination d7 - d5 - d4 + d2 - 4 * g2 - 6 * g3

theorem small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 5 ∧ a 5 = 10 ∧ a 6 = 13 ∧
    a 7 = 22 ∧ a 8 = 33 ∧ a 9 = 40 ∧ a 10 = 51 ∧ a 11 = 68 ∧ a 12 = 73 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMAA230550Helpers

open OMAA230550Helpers OMA.S_oeis_a230550 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230550.main := by
  have h0 : constantCoeff ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2) : PowerSeries ℚ) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq h0]
  have hL : (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2)) : ℚ⟦X⟧) =
      PowerSeries.mk (fun n => (a n : ℚ)) - X ^ 2 * PowerSeries.mk (fun n => (a n : ℚ))
        - X ^ 3 * PowerSeries.mk (fun n => (a n : ℚ)) + X ^ 5 * PowerSeries.mk (fun n => (a n : ℚ))
        - X ^ 6 * PowerSeries.mk (fun n => (a n : ℚ)) + X ^ 8 * PowerSeries.mk (fun n => (a n : ℚ))
        + X ^ 9 * PowerSeries.mk (fun n => (a n : ℚ)) - X ^ 11 * PowerSeries.mk (fun n => (a n : ℚ)) := by
    ring
  have hR : (X ^ 2 * (-2 * X ^ 10 + X ^ 9 + 2 * X ^ 8 + 8 * X ^ 7 + 11 * X ^ 6 + 8 * X ^ 5 +
          6 * X ^ 4 + 7 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1) : ℚ⟦X⟧) =
      X ^ 2 + C (2 : ℚ) * X ^ 3 + C (4 : ℚ) * X ^ 4 + C (7 : ℚ) * X ^ 5 + C (6 : ℚ) * X ^ 6
        + C (8 : ℚ) * X ^ 7 + C (11 : ℚ) * X ^ 8 + C (8 : ℚ) * X ^ 9 + C (2 : ℚ) * X ^ 10
        + X ^ 11 - C (2 : ℚ) * X ^ 12 := by
    simp only [map_ofNat]; ring
  rw [hL, hR]
  ext k
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge k 13 with hk | hk
  · obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := small
    interval_cases k <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 13 := ⟨k - 13, by omega⟩
    rw [if_pos (by omega : 2 ≤ m + 13), if_pos (by omega : 3 ≤ m + 13), if_pos (by omega : 5 ≤ m + 13),
      if_pos (by omega : 6 ≤ m + 13), if_pos (by omega : 8 ≤ m + 13), if_pos (by omega : 9 ≤ m + 13),
      if_pos (by omega : 11 ≤ m + 13),
      if_neg (by omega : ¬ m + 13 = 2), if_neg (by omega : ¬ m + 13 = 3),
      if_neg (by omega : ¬ m + 13 = 4), if_neg (by omega : ¬ m + 13 = 5),
      if_neg (by omega : ¬ m + 13 = 6), if_neg (by omega : ¬ m + 13 = 7),
      if_neg (by omega : ¬ m + 13 = 8), if_neg (by omega : ¬ m + 13 = 9),
      if_neg (by omega : ¬ m + 13 = 10), if_neg (by omega : ¬ m + 13 = 11),
      if_neg (by omega : ¬ m + 13 = 12),
      show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega,
      show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega,
      show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega,
      show m + 13 - 11 = m + 2 by omega]
    have h := key m
    generalize (a (m + 13) : ℚ) = x13 at *
    generalize (a (m + 11) : ℚ) = x11 at *
    generalize (a (m + 10) : ℚ) = x10 at *
    generalize (a (m + 8) : ℚ) = x8 at *
    generalize (a (m + 7) : ℚ) = x7 at *
    generalize (a (m + 5) : ℚ) = x5 at *
    generalize (a (m + 4) : ℚ) = x4 at *
    generalize (a (m + 2) : ℚ) = x2 at *
    linear_combination h
