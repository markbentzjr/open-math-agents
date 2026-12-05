import OMAStatements.S_mo_249509
import Mathlib

namespace OMA.P249509

open OMA.S_mo_249509

theorem main : ∀ p : ℝ, -1 ≤ p → p ≤ 1 →
    ContDiffOn ℝ 2 (fun x : ℝ => x ^ p) (Set.Ioi 0) ∧
    ∀ x : ℝ, 0 < x →
      0 < x ^ p ∧
      0 ≤ x ^ p - x * deriv (fun y : ℝ => y ^ p) x
            - x ^ 2 * deriv (deriv (fun y : ℝ => y ^ p)) x := by
  intro p hp1 hp2
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  · intro x hx
    refine ⟨Real.rpow_pos_of_pos hx p, ?_⟩
    have h1 : deriv (fun y : ℝ => y ^ p) = fun y => p * y ^ (p - 1) := by
      funext y; exact Real.deriv_rpow_const y p
    have h2 : deriv (fun y : ℝ => p * y ^ (p - 1)) x = p * ((p - 1) * x ^ (p - 1 - 1)) := by
      rw [deriv_const_mul_field']
      simp only [Real.deriv_rpow_const]
    rw [h1, h2]
    beta_reduce
    have e1 : x ^ (p - 1) = x ^ p / x := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    have e2 : x ^ (p - 1 - 1) = x ^ p / x ^ 2 := by
      rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one]
      field_simp
    rw [e1, e2]
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
    have : x ^ p - x * (p * (x ^ p / x)) - x ^ 2 * (p * ((p - 1) * (x ^ p / x ^ 2)))
        = x ^ p * (1 - p ^ 2) := by
      field_simp
      ring
    rw [this]
    exact mul_nonneg hxp.le (by nlinarith)

end OMA.P249509

theorem OMA.solution : type_of% @OMA.S_mo_249509.main := OMA.P249509.main
