import OMAStatements.S_oeis_a230549
import Mathlib

open OMA.S_oeis_a230549
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a230549.main := by
  have h0 : ∀ q : ℕ, a (6 * q + 0) = 12 * (q:ℤ)^2 := by
    intro q; simp only [a, patterns]; rw [show (6 * q + 0) / 2 = 3 * q + 0 by omega, show (6 * q + 0) / 3 = 2 * q + 0 by omega, if_neg (by omega)]; push_cast; ring
  have h1 : ∀ q : ℕ, a (6 * q + 1) = 12 * (q:ℤ)^2 + 12 * q - 3 := by
    intro q; simp only [a, patterns]; rw [show (6 * q + 1) / 2 = 3 * q + 0 by omega, show (6 * q + 1) / 3 = 2 * q + 0 by omega, if_pos (by omega)]; push_cast; ring
  have h2 : ∀ q : ℕ, a (6 * q + 2) = 12 * (q:ℤ)^2 + 16 * q + 4 := by
    intro q; simp only [a, patterns]; rw [show (6 * q + 2) / 2 = 3 * q + 1 by omega, show (6 * q + 2) / 3 = 2 * q + 0 by omega, if_neg (by omega)]; push_cast; ring
  have h3 : ∀ q : ℕ, a (6 * q + 3) = 12 * (q:ℤ)^2 + 16 * q + 5 := by
    intro q; simp only [a, patterns]; rw [show (6 * q + 3) / 2 = 3 * q + 1 by omega, show (6 * q + 3) / 3 = 2 * q + 1 by omega, if_neg (by omega)]; push_cast; ring
  have h4 : ∀ q : ℕ, a (6 * q + 4) = 12 * (q:ℤ)^2 + 20 * q + 8 := by
    intro q; simp only [a, patterns]; rw [show (6 * q + 4) / 2 = 3 * q + 2 by omega, show (6 * q + 4) / 3 = 2 * q + 1 by omega, if_neg (by omega)]; push_cast; ring
  have h5 : ∀ q : ℕ, a (6 * q + 5) = 12 * (q:ℤ)^2 + 32 * q + 13 := by
    intro q; simp only [a, patterns]; rw [show (6 * q + 5) / 2 = 3 * q + 2 by omega, show (6 * q + 5) / 3 = 2 * q + 1 by omega, if_pos (by omega)]; push_cast; ring
  have hq : ∀ F : PowerSeries ℤ, F * ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2)) = F - F * X ^ 2 - F * X ^ 3 + F * X ^ 5 - F * X ^ 6 + F * X ^ 8 + F * X ^ 9 - F * X ^ 11 := by
    intro F; ring
  have hr : (X ^ 2 * (-3 * X ^ 10 - 4 * X ^ 8 + 3 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 - X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 5 * X + 4) : PowerSeries ℤ) = C (4 : ℤ) * X ^ 2 + C (5 : ℤ) * X ^ 3 + C (4 : ℤ) * X ^ 4 + C (4 : ℤ) * X ^ 5 - C (1 : ℤ) * X ^ 6 + C (4 : ℤ) * X ^ 7 + C (8 : ℤ) * X ^ 8 + C (3 : ℤ) * X ^ 9 - C (4 : ℤ) * X ^ 10 - C (3 : ℤ) * X ^ 12 := by
    simp only [map_ofNat, map_one]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk]
  by_cases hn : n < 13
  · interval_cases n <;> simp [a, patterns]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    simp
    obtain ⟨q, r, hr6, rfl⟩ : ∃ q r, r < 6 ∧ m = 6 * q + r := ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 6).symm⟩
    interval_cases r
    · rw [show 6 * q + 0 + 13 = 6 * (q + 2) + 1 by ring, show 6 * q + 0 + 11 = 6 * (q + 1) + 5 by ring, show 6 * q + 0 + 10 = 6 * (q + 1) + 4 by ring, show 6 * q + 0 + 8 = 6 * (q + 1) + 2 by ring, show 6 * q + 0 + 7 = 6 * (q + 1) + 1 by ring, show 6 * q + 0 + 5 = 6 * (q + 0) + 5 by ring, show 6 * q + 0 + 4 = 6 * (q + 0) + 4 by ring, show 6 * q + 0 + 2 = 6 * (q + 0) + 2 by ring, h1 (q + 2), h5 (q + 1), h4 (q + 1), h2 (q + 1), h1 (q + 1), h5 (q + 0), h4 (q + 0), h2 (q + 0)]; push_cast; ring
    · rw [show 6 * q + 1 + 13 = 6 * (q + 2) + 2 by ring, show 6 * q + 1 + 11 = 6 * (q + 2) + 0 by ring, show 6 * q + 1 + 10 = 6 * (q + 1) + 5 by ring, show 6 * q + 1 + 8 = 6 * (q + 1) + 3 by ring, show 6 * q + 1 + 7 = 6 * (q + 1) + 2 by ring, show 6 * q + 1 + 5 = 6 * (q + 1) + 0 by ring, show 6 * q + 1 + 4 = 6 * (q + 0) + 5 by ring, show 6 * q + 1 + 2 = 6 * (q + 0) + 3 by ring, h2 (q + 2), h0 (q + 2), h5 (q + 1), h3 (q + 1), h2 (q + 1), h0 (q + 1), h5 (q + 0), h3 (q + 0)]; push_cast; ring
    · rw [show 6 * q + 2 + 13 = 6 * (q + 2) + 3 by ring, show 6 * q + 2 + 11 = 6 * (q + 2) + 1 by ring, show 6 * q + 2 + 10 = 6 * (q + 2) + 0 by ring, show 6 * q + 2 + 8 = 6 * (q + 1) + 4 by ring, show 6 * q + 2 + 7 = 6 * (q + 1) + 3 by ring, show 6 * q + 2 + 5 = 6 * (q + 1) + 1 by ring, show 6 * q + 2 + 4 = 6 * (q + 1) + 0 by ring, show 6 * q + 2 + 2 = 6 * (q + 0) + 4 by ring, h3 (q + 2), h1 (q + 2), h0 (q + 2), h4 (q + 1), h3 (q + 1), h1 (q + 1), h0 (q + 1), h4 (q + 0)]; push_cast; ring
    · rw [show 6 * q + 3 + 13 = 6 * (q + 2) + 4 by ring, show 6 * q + 3 + 11 = 6 * (q + 2) + 2 by ring, show 6 * q + 3 + 10 = 6 * (q + 2) + 1 by ring, show 6 * q + 3 + 8 = 6 * (q + 1) + 5 by ring, show 6 * q + 3 + 7 = 6 * (q + 1) + 4 by ring, show 6 * q + 3 + 5 = 6 * (q + 1) + 2 by ring, show 6 * q + 3 + 4 = 6 * (q + 1) + 1 by ring, show 6 * q + 3 + 2 = 6 * (q + 0) + 5 by ring, h4 (q + 2), h2 (q + 2), h1 (q + 2), h5 (q + 1), h4 (q + 1), h2 (q + 1), h1 (q + 1), h5 (q + 0)]; push_cast; ring
    · rw [show 6 * q + 4 + 13 = 6 * (q + 2) + 5 by ring, show 6 * q + 4 + 11 = 6 * (q + 2) + 3 by ring, show 6 * q + 4 + 10 = 6 * (q + 2) + 2 by ring, show 6 * q + 4 + 8 = 6 * (q + 2) + 0 by ring, show 6 * q + 4 + 7 = 6 * (q + 1) + 5 by ring, show 6 * q + 4 + 5 = 6 * (q + 1) + 3 by ring, show 6 * q + 4 + 4 = 6 * (q + 1) + 2 by ring, show 6 * q + 4 + 2 = 6 * (q + 1) + 0 by ring, h5 (q + 2), h3 (q + 2), h2 (q + 2), h0 (q + 2), h5 (q + 1), h3 (q + 1), h2 (q + 1), h0 (q + 1)]; push_cast; ring
    · rw [show 6 * q + 5 + 13 = 6 * (q + 3) + 0 by ring, show 6 * q + 5 + 11 = 6 * (q + 2) + 4 by ring, show 6 * q + 5 + 10 = 6 * (q + 2) + 3 by ring, show 6 * q + 5 + 8 = 6 * (q + 2) + 1 by ring, show 6 * q + 5 + 7 = 6 * (q + 2) + 0 by ring, show 6 * q + 5 + 5 = 6 * (q + 1) + 4 by ring, show 6 * q + 5 + 4 = 6 * (q + 1) + 3 by ring, show 6 * q + 5 + 2 = 6 * (q + 1) + 1 by ring, h0 (q + 3), h4 (q + 2), h3 (q + 2), h1 (q + 2), h0 (q + 2), h4 (q + 1), h3 (q + 1), h1 (q + 1)]; push_cast; ring
