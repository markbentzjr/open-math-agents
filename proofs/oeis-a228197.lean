import OMAStatements.S_oeis_a228197
import Mathlib

open OMA.S_oeis_a228197
open PowerSeries

namespace Pa228197

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem sq_step (S E : PowerSeries ℚ) (h : S ^ 2 = E) : 2 * E * d⁄dX ℚ S = d⁄dX ℚ E * S := by
  have h1 := congrArg (d⁄dX ℚ) h
  simp only [pow_two, Derivation.leibniz, smul_eq_mul] at h1
  linear_combination (-2 * d⁄dX ℚ S) * h + S * h1

theorem th_step (P B U V S : PowerSeries ℚ) (h : P * B = U + V * S) :
    d⁄dX ℚ P * B + P * d⁄dX ℚ B = d⁄dX ℚ U + d⁄dX ℚ V * S + V * d⁄dX ℚ S := by
  have h1 := congrArg (d⁄dX ℚ) h
  simp only [Derivation.leibniz, map_add, smul_eq_mul] at h1
  linear_combination h1

theorem ne_of_coeff (p : PowerSeries ℚ) (m : ℕ) (h : coeff m p ≠ 0) : p ≠ 0 := by
  rintro rfl; simp at h

set_option maxHeartbeats 2000000 in
theorem ode (S A : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X)
    (hL : (1 - 6 * X + 8 * X ^ 2) * A = (1 - 2 * X) + (-2 * X) * S) :
    (1 - 6 * X + 4 * X ^ 2 + 16 * X ^ 3) * (A) + (-1 + 10 * X - 32 * X ^ 2 + 32 * X ^ 3) * (X * d⁄dX ℚ A) = 1 - 6 * X + 4 * X ^ 2 := by
  have hdD : d⁄dX ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
      simp [nC, Derivation.leibniz] <;> ring
  have hS1 := sq_step S _ hS
  rw [hdD] at hS1
  have dP1 : d⁄dX ℚ (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ) = -6 + 16 * X := by
      simp [nC, Derivation.leibniz] <;> simp only [map_ofNat] <;> push_cast <;> ring
  have dU1 : d⁄dX ℚ (1 - 2 * X : PowerSeries ℚ) = -2 := by
      simp [nC, Derivation.leibniz] <;> ring
  have dV1 : d⁄dX ℚ (-2 * X : PowerSeries ℚ) = -2 := by
      simp [nC, Derivation.leibniz] <;> ring
  have E1 := th_step _ _ _ _ _ hL
  simp only [dP1, dU1, dV1] at E1
  have L1 : (-1 + 12 * X - 52 * X ^ 2 + 96 * X ^ 3 - 64 * X ^ 4) * (X * d⁄dX ℚ A) = (-4 * X + 16 * X ^ 2 - 16 * X ^ 3) + (2 * X - 4 * X ^ 2 - 8 * X ^ 3) * S := by
    linear_combination (-X + 6 * X ^ 2 - 8 * X ^ 3) * E1 + (-6 * X + 16 * X ^ 2) * hL + (X ^ 2 - 2 * X ^ 3) * hS1
  have key : (-1 + 12 * X - 52 * X ^ 2 + 96 * X ^ 3 - 64 * X ^ 4) * (((1 - 6 * X + 4 * X ^ 2 + 16 * X ^ 3) * (A) + (-1 + 10 * X - 32 * X ^ 2 + 32 * X ^ 3) * (X * d⁄dX ℚ A)) - (1 - 6 * X + 4 * X ^ 2)) = 0 := by
    linear_combination (-1 + 12 * X - 48 * X ^ 2 + 56 * X ^ 3 + 64 * X ^ 4 - 128 * X ^ 5) * hL + (-1 + 10 * X - 32 * X ^ 2 + 32 * X ^ 3) * L1
  have hne : (-1 + 12 * X - 52 * X ^ 2 + 96 * X ^ 3 - 64 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
    apply ne_of_coeff _ 0
    simp [nC, coeff_X, coeff_one, coeff_C_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

theorem S_sq : S ^ 2 = 1 - 4 * X := by
  have hB : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = (1 + X : PowerSeries ℚ) := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    norm_num
    simpa using binomialSeries_nat (A := ℚ) (R := ℚ) 1
  have h0 : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  unfold S
  rw [← subst_pow h0, hB, ← coe_substAlgHom h0, map_add, map_one,
    coe_substAlgHom, subst_X h0, R]
  ring

theorem gf_eq : (1 - 6 * X + 8 * X ^ 2) * ((1 - 2 * X + (-2 * X) * S) * (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹) = 1 - 2 * X + (-2 * X) * S := by
  have hd : constantCoeff (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, constantCoeff_X, constantCoeff_one,
      map_ofNat]
    norm_num
  have hinv := PowerSeries.mul_inv_cancel (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ) hd
  linear_combination (1 - 2 * X + (-2 * X) * S) * hinv

end Pa228197

theorem OMA.solution : type_of% @OMA.S_oeis_a228197.main := by
  intro n hn
  have hL := Pa228197.gf_eq
  have ha : ∀ m, a m = coeff (m) ((1 - 2 * X + (-2 * X) * S) * (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹) := fun m => rfl
  generalize ((1 - 2 * X + (-2 * X) * S) * (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹) = A at hL ha
  have hL' : (1 - 6 * X + 8 * X ^ 2) * A = (1 - 2 * X) + (-2 * X) * S := by
    linear_combination hL
  have e := congrArg (coeff (n)) (Pa228197.ode S A Pa228197.S_sq hL')
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
  simp only [ha, add_assoc]
  simp only [Pa228197.nC, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, map_neg, coeff_C_mul, Pa228197.cXd, coeff_succ_X_mul, coeff_derivative, coeff_X, coeff_one] at e
  simp at e
  push_cast at e ⊢
  linear_combination e
