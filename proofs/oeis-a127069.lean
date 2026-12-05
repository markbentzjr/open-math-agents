import OMAStatements.S_oeis_a127069
import Mathlib

open OMA.S_oeis_a127069

theorem ha (n : ℕ) : a n = (2 ^ (n - 1) + 1) * (2 * 2 ^ (n - 1) + 1) := by
  unfold a
  have h2 : 2 ≤ 2 ^ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  generalize hα : 2 ^ 2 ^ (n - 1) - 1 = α
  have hα0 : 0 < α := by omega
  generalize 2 ^ (n - 1) = t
  rw [show (t + 1) * (2 * α * t + α) = ((t + 1) * (2 * t + 1)) * α by ring,
    Nat.mul_div_cancel _ hα0]

theorem haz (n : ℕ) : (a (n + 1) : ℤ) = (2 ^ n + 1) * (2 * 2 ^ n + 1) := by
  rw [ha]; simp

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a127069.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hL : (PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) *
        ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X)) : PowerSeries ℤ) =
        PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) -
          C (7 : ℤ) * (PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) * X ^ 1) +
          C (14 : ℤ) * (PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) * X ^ 2) -
          C (8 : ℤ) * (PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) * X ^ 3) := by
      simp only [map_ofNat]; ring
    have hR : (3 * PowerSeries.X ^ 2 * (5 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2) :
        PowerSeries ℤ) = X ^ 2 * C (15 : ℤ) - X ^ 3 * C (60 : ℤ) + X ^ 4 * C (48 : ℤ) := by
      simp only [map_ofNat]; ring
    rw [hL, hR]
    ext m
    simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_X_pow_mul',
      coeff_C]
    rcases m with _ | _ | _ | _ | _ | m
    · simp
    · simp
    · simp [haz]
    · simp [haz]
    · simp [haz]
    · simp only [show m + 1 + 1 + 1 + 1 + 1 = m + 5 by ring]
      have f1 : 2 ≤ m + 5 := by omega
      have f2 : 1 ≤ m + 5 := by omega
      have f3 : 3 ≤ m + 5 := by omega
      have f4 : 4 ≤ m + 5 := by omega
      have g1 : 2 ≤ m + 5 - 1 := by omega
      have g2 : 2 ≤ m + 5 - 2 := by omega
      have g3 : 2 ≤ m + 5 - 3 := by omega
      have k2 : m + 5 - 2 ≠ 0 := by omega
      have k3 : m + 5 - 3 ≠ 0 := by omega
      have k4 : m + 5 - 4 ≠ 0 := by omega
      simp only [f1, f2, f3, f4, g1, g2, g3, k2, k3, k4, ↓reduceIte]
      rw [show m + 5 - 1 = (m + 3) + 1 by omega, show m + 5 - 2 = (m + 2) + 1 by omega,
        show m + 5 - 3 = (m + 1) + 1 by omega, show m + 5 = (m + 4) + 1 by omega, haz, haz, haz, haz]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 = (m + 4) + 1 by ring, show m + 4 + 1 - 1 = (m + 3) + 1 by omega,
      show m + 4 + 1 - 2 = (m + 2) + 1 by omega, show m + 4 + 1 - 3 = (m + 1) + 1 by omega,
      haz, haz, haz, haz]
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [ha, show m + 1 - 1 = m by omega, pow_succ, pow_succ,
      show 4 = 2 * 2 by rfl, mul_pow]
    rw [show 2 + 3 * (2 ^ m * 2) + 2 ^ m * 2 ^ m * (2 * 2) = 2 * ((2 ^ m + 1) * (2 * 2 ^ m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
