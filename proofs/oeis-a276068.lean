import OMAStatements.S_oeis_a276068
import Mathlib

open PowerSeries in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a276068.main := by
  intro S G hS hS0 hG n hn
  have hD : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ =>
    Derivation.map_natCast (d⁄dX ℚ) k
  obtain ⟨S1, hS1⟩ : ∃ Z, d⁄dX ℚ S = Z := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ Z, d⁄dX ℚ G = Z := ⟨_, rfl⟩
  have ne0c : ∀ F : ℚ⟦X⟧, constantCoeff F ≠ 0 → F ≠ 0 := by
    intro F hF h
    rw [h] at hF
    simp at hF
  have n2 : (2 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by rw [map_ofNat]; norm_num)
  have dS : 2 * S * S1 = (4*X ^ 3 + 4*X - 4) := by
    have := congrArg (d⁄dX ℚ) hS
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hS1, hG1] at this
    push_cast at this
    linear_combination this
  have rS : 2 * (X ^ 4 + 2*X ^ 2 - 4*X + 1) * S1 - (4*X ^ 3 + 4*X - 4) * S = 0 := by
    linear_combination S * dS - 2 * S1 * hS
  have zS : (X ^ 4 + 2*X ^ 2 - 4*X + 1 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by simp)
  have Q0 : (-4*X ^ 2 + 2*X) * (2 * (-4*X ^ 2 + 2*X) * (X ^ 4 + 2*X ^ 2 - 4*X + 1)) ^ 0 * G = (X ^ 3 + X ^ 2 - 3*X + 1) + (X - 1) * S := by
    linear_combination hG
  have Q1 : (-4*X ^ 2 + 2*X) * (2 * (-4*X ^ 2 + 2*X) * (X ^ 4 + 2*X ^ 2 - 4*X + 1)) ^ 1 * G1 = (-8*X ^ 8 + 8*X ^ 7 - 36*X ^ 6 + 64*X ^ 5 - 84*X ^ 4 + 120*X ^ 3 - 92*X ^ 2 + 32*X - 4) + (-8*X ^ 6 + 8*X ^ 5 - 4*X ^ 4 - 24*X ^ 3 + 48*X ^ 2 - 24*X + 4) * S := by
    have := congrArg (d⁄dX ℚ) Q0
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hS1, hG1] at this
    push_cast at this
    linear_combination (2 * (-4*X ^ 2 + 2*X) * (X ^ 4 + 2*X ^ 2 - 4*X + 1)) * this - (-16*X ^ 5 + 4*X ^ 4 - 32*X ^ 3 + 72*X ^ 2 - 32*X + 4) * Q0 + (-4*X ^ 3 + 6*X ^ 2 - 2*X) * rS
  have hd0 : (-4*X ^ 2 + 2*X : ℚ⟦X⟧) ≠ 0 := by
    have h : (2 * X * (1 - 2 * X) : ℚ⟦X⟧) ≠ 0 := mul_ne_zero (mul_ne_zero n2 X_ne_zero) (ne0c _ (by simp))
    intro h'
    exact h (by linear_combination h')
  have hm : ((2 * (-4*X ^ 2 + 2*X) * (X ^ 4 + 2*X ^ 2 - 4*X + 1)) : ℚ⟦X⟧) ≠ 0 := mul_ne_zero (mul_ne_zero n2 hd0) zS
  have hL : (2*X ^ 5 + X ^ 3 + 7*X ^ 2 - 5*X + 1) * G + (-2*X ^ 6 + X ^ 5 - 4*X ^ 4 + 10*X ^ 3 - 6*X ^ 2 + X) * G1 - (-X ^ 5 + 3*X ^ 4 - 5*X ^ 3 + 3*X ^ 2) = 0 := by
    have h3 : ((-4*X ^ 2 + 2*X) * (2 * (-4*X ^ 2 + 2*X) * (X ^ 4 + 2*X ^ 2 - 4*X + 1)) ^ 1) * ((2*X ^ 5 + X ^ 3 + 7*X ^ 2 - 5*X + 1) * G + (-2*X ^ 6 + X ^ 5 - 4*X ^ 4 + 10*X ^ 3 - 6*X ^ 2 + X) * G1 - (-X ^ 5 + 3*X ^ 4 - 5*X ^ 3 + 3*X ^ 2)) = 0 := by
      linear_combination ((2*X ^ 5 + X ^ 3 + 7*X ^ 2 - 5*X + 1) * (2 * (-4*X ^ 2 + 2*X) * (X ^ 4 + 2*X ^ 2 - 4*X + 1)) ^ 1) * Q0 + ((-2*X ^ 6 + X ^ 5 - 4*X ^ 4 + 10*X ^ 3 - 6*X ^ 2 + X) * (2 * (-4*X ^ 2 + 2*X) * (X ^ 4 + 2*X ^ 2 - 4*X + 1)) ^ 0) * Q1
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hd0 (pow_ne_zero 1 hm))
  have θc : ∀ (F : ℚ⟦X⟧) (m : ℕ), coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by
    intro F m
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hLθ : (C (1 : ℚ) * G + C (1 : ℚ) * (X * G1)) +
      X ^ 1 * (C (-5 : ℚ) * G + C (-6 : ℚ) * (X * G1)) +
      X ^ 2 * (C (7 : ℚ) * G + C (10 : ℚ) * (X * G1)) +
      X ^ 3 * (C (1 : ℚ) * G + C (-4 : ℚ) * (X * G1)) +
      X ^ 4 * (C (1 : ℚ) * (X * G1)) +
      X ^ 5 * (C (2 : ℚ) * G + C (-2 : ℚ) * (X * G1)) = C (3 : ℚ) * X ^ 2 + C (-5 : ℚ) * X ^ 3 + C (3 : ℚ) * X ^ 4 + C (-1 : ℚ) * X ^ 5 := by
    simp only [map_neg, map_ofNat, map_one]
    linear_combination hL
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
  have key := congrArg (coeff (j + 7)) hLθ
  subst hG1
  simp only [map_add, map_zero, coeff_C_mul, coeff_X_pow_mul', θc, coeff_X_pow] at key
  have e1 : j + 7 - 1 = j + 6 := by omega
  have c1 : 1 ≤ j + 7 := by omega
  have e2 : j + 7 - 2 = j + 5 := by omega
  have c2 : 2 ≤ j + 7 := by omega
  have e3 : j + 7 - 3 = j + 4 := by omega
  have c3 : 3 ≤ j + 7 := by omega
  have e4 : j + 7 - 4 = j + 3 := by omega
  have c4 : 4 ≤ j + 7 := by omega
  have e5 : j + 7 - 5 = j + 2 := by omega
  have c5 : 5 ≤ j + 7 := by omega
  have d2 : ¬ (j + 7 = 2) := by omega
  have d3 : ¬ (j + 7 = 3) := by omega
  have d4 : ¬ (j + 7 = 4) := by omega
  have d5 : ¬ (j + 7 = 5) := by omega
  simp only [if_pos c1, e1, if_pos c2, e2, if_pos c3, e3, if_pos c4, e4, if_pos c5, e5, if_neg d2, if_neg d3, if_neg d4, if_neg d5] at key
  rw [e1, e2, e3, e4, e5]
  push_cast at key ⊢
  linear_combination (1 : ℚ) * key
