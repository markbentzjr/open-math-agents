import OMAStatements.S_mo_224329
import Mathlib

-- Problem: Unit in cyclotomic field (MathOverflow 224329)
-- Credit: @yhay81
--
-- For each n in {3, 4, 7, 10, 24} we derive the cyclotomic relation Φ_n(ζ) = 0 from
-- ζ ^ n = 1 and ζ ^ l ≠ 1 for the relevant proper divisors l, and give an explicit
-- integer polynomial p with (2ζ² + ζ + 2) p(ζ) ≡ ζ mod Φ_n, so p(ζ) inverts 1 + 2 (ζ + ζ⁻¹).

namespace OMA.P224329

open Polynomial

theorem key (ζ : ℂ) (hz : ζ ≠ 0) (P K pv : ℂ) (hP : P = 0)
    (hK : (2 * ζ ^ 2 + ζ + 2) * pv - ζ = K * P) :
    (1 + 2 * (ζ + ζ⁻¹)) * pv = 1 := by
  have hw : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hz
  have hK' : (2 * ζ ^ 2 + ζ + 2) * pv - ζ = 0 := by rw [hK, hP, mul_zero]
  linear_combination ζ⁻¹ * hK' + (1 - (1 + 2 * ζ) * pv) * hw

theorem n3 (ζ : ℂ) (h : IsPrimitiveRoot ζ 3) :
    ∃ p : Polynomial ℤ, (1 + 2 * (ζ + ζ⁻¹)) * aeval ζ p = 1 := by
  have h1 : ζ ^ 3 = 1 := h.pow_eq_one
  have h2 : ζ ^ 1 ≠ 1 := h.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num)
  have hz : ζ ≠ 0 := by rintro rfl; norm_num at h1
  have hP : 1 + ζ + ζ ^ 2 = 0 := by
    have : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linear_combination h3) h2
    · exact h3
  refine ⟨-1, key ζ hz _ (-2) _ hP ?_⟩
  simp
  ring

theorem n4 (ζ : ℂ) (h : IsPrimitiveRoot ζ 4) :
    ∃ p : Polynomial ℤ, (1 + 2 * (ζ + ζ⁻¹)) * aeval ζ p = 1 := by
  have h1 : ζ ^ 4 = 1 := h.pow_eq_one
  have h2 : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
  have hz : ζ ≠ 0 := by rintro rfl; norm_num at h1
  have hP : 1 + ζ ^ 2 = 0 := by
    have : (ζ ^ 2 - 1) * (1 + ζ ^ 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linear_combination h3) h2
    · exact h3
  refine ⟨1, key ζ hz _ 2 _ hP ?_⟩
  simp
  ring

theorem n7 (ζ : ℂ) (h : IsPrimitiveRoot ζ 7) :
    ∃ p : Polynomial ℤ, (1 + 2 * (ζ + ζ⁻¹)) * aeval ζ p = 1 := by
  have h1 : ζ ^ 7 = 1 := h.pow_eq_one
  have h2 : ζ ^ 1 ≠ 1 := h.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num)
  have hz : ζ ≠ 0 := by rintro rfl; norm_num at h1
  have hP : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linear_combination h3) h2
    · exact h3
  refine ⟨3 - 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5,
    key ζ hz _ (6 - 4 * ζ) _ hP ?_⟩
  simp [map_ofNat]
  ring

theorem n10 (ζ : ℂ) (h : IsPrimitiveRoot ζ 10) :
    ∃ p : Polynomial ℤ, (1 + 2 * (ζ + ζ⁻¹)) * aeval ζ p = 1 := by
  have h1 : ζ ^ 10 = 1 := h.pow_eq_one
  have h2 : ζ ^ 5 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2' : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
  have hz : ζ ≠ 0 := by rintro rfl; norm_num at h1
  have h5 : ζ ^ 5 + 1 = 0 := by
    have : (ζ ^ 5 - 1) * (ζ ^ 5 + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linear_combination h3) h2
    · exact h3
  have hP : 1 - ζ + ζ ^ 2 - ζ ^ 3 + ζ ^ 4 = 0 := by
    have : (ζ + 1) * (1 - ζ + ζ ^ 2 - ζ ^ 3 + ζ ^ 4) = 0 := by linear_combination h5
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linear_combination (ζ - 1) * h3) h2'
    · exact h3
  refine ⟨-1 + 2 * X ^ 2 - 2 * X ^ 3, key ζ hz _ (-2 - 4 * ζ) _ hP ?_⟩
  simp [map_ofNat]
  ring

theorem n24 (ζ : ℂ) (h : IsPrimitiveRoot ζ 24) :
    ∃ p : Polynomial ℤ, (1 + 2 * (ζ + ζ⁻¹)) * aeval ζ p = 1 := by
  have h1 : ζ ^ 24 = 1 := h.pow_eq_one
  have h2 : ζ ^ 12 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2' : ζ ^ 8 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hz : ζ ≠ 0 := by rintro rfl; norm_num at h1
  have h12 : ζ ^ 12 + 1 = 0 := by
    have : (ζ ^ 12 - 1) * (ζ ^ 12 + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linear_combination h3) h2
    · exact h3
  have hP : 1 - ζ ^ 4 + ζ ^ 8 = 0 := by
    have : (ζ ^ 4 + 1) * (1 - ζ ^ 4 + ζ ^ 8) = 0 := by linear_combination h12
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linear_combination (ζ ^ 4 - 1) * h3) h2'
    · exact h3
  refine ⟨-7 - 2 * X + 8 * X ^ 2 - 2 * X ^ 3 + 8 * X ^ 5 - 4 * X ^ 6 - 6 * X ^ 7,
    key ζ hz _ (-14 - 12 * ζ) _ hP ?_⟩
  simp [map_ofNat]
  ring

theorem main_true :
    ∀ n : ℕ, (n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 10 ∨ n = 24) →
      ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
        ∃ p : Polynomial ℤ, (1 + 2 * (ζ + ζ⁻¹)) * Polynomial.aeval ζ p = 1 := by
  rintro n (rfl | rfl | rfl | rfl | rfl) ζ h
  · exact n3 ζ h
  · exact n4 ζ h
  · exact n7 ζ h
  · exact n10 ζ h
  · exact n24 ζ h

end OMA.P224329

theorem OMA.solution : type_of% @OMA.S_mo_224329.main := OMA.P224329.main_true
