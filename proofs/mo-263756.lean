import OMAStatements.S_mo_263756
import Mathlib

open Finset OMA.S_mo_263756

private theorem geom_invariant (N k r : ℕ) (ω : ℂ) (hw : IsPrimitiveRoot ω N) :
    (ω ^ k) ^ r * (∑ j ∈ range N, ω ^ (j * r)) = ∑ j ∈ range N, ω ^ (j * r) := by
  by_cases he : ω ^ r = 1
  · simp [pow_right_comm ω k r, he]
  · have hz := geom_sum_eq he N
    rw [pow_right_comm ω r N, hw.pow_eq_one, one_pow, sub_self, zero_div] at hz
    simp only [← pow_mul, Nat.mul_comm r] at hz
    simp [hz]
private theorem den_rescale (N k : ℕ) (ω : ℂ) (hw : IsPrimitiveRoot ω N) :
    PowerSeries.rescale (ω ^ k) (denominator N k ω) = denominator N k ω := by
  ext r
  simp only [PowerSeries.coeff_rescale, denominator, PowerSeries.coeff_mk]
  have h := geom_invariant N k r ω hw
  linear_combination ((k.factorial : ℂ) / ((k+r).factorial : ℂ)) *
    (1 / (N : ℂ))^r / (N : ℂ) * h

private theorem den_const (N k : ℕ) (ω : ℂ) (hN : 0 < N) :
    PowerSeries.constantCoeff (denominator N k ω) = 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [denominator, hN', Nat.factorial_ne_zero]
private theorem den_inv_rescale (N k : ℕ) (ω : ℂ) (hN : 0 < N)
    (hw : IsPrimitiveRoot ω N) :
    PowerSeries.rescale (ω ^ k) ((denominator N k ω)⁻¹) = (denominator N k ω)⁻¹ := by
  have hc : PowerSeries.constantCoeff (denominator N k ω) ≠ 0 := by rw [den_const N k ω hN]; norm_num
  apply (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr
  simpa only [map_mul, den_rescale N k ω hw, map_one] using
    congrArg (PowerSeries.rescale (ω ^ k)) (PowerSeries.inv_mul_cancel _ hc)

theorem OMA.solution : type_of% @OMA.S_mo_263756.main := by
  intro N k hN hk ω hw z n
  have hg : generating N k ω (affinityShift N k ω + ω^k*z) =
      PowerSeries.rescale (ω^k) (generating N k ω z) := by
    unfold generating
    rw [map_mul, den_inv_rescale N k ω hN hw, PowerSeries.rescale_rescale]
    congr 1
    unfold affinityShift
    ring
  unfold polynomialValue
  rw [hg, PowerSeries.coeff_rescale]
  ring
