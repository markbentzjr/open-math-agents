import OMAStatements.S_mo_225832
import Mathlib

namespace MO225832

open Pointwise

abbrev E := EuclideanSpace ℝ (Fin 1)

lemma f_eq (y : E) :
    sInf {t : ℝ | 0 ≤ t ∧ y ∈ t • convexHull ℝ (Metric.closedBall (0 : E) 1)} = ‖y‖ := by
  rw [(convex_closedBall (0 : E) 1).convexHull_eq]
  have : {t : ℝ | 0 ≤ t ∧ y ∈ t • Metric.closedBall (0 : E) 1} = Set.Ici ‖y‖ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ici]
    constructor
    · rintro ⟨ht, hy⟩
      rw [smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht,
        mul_one, Metric.mem_closedBall, dist_zero_right] at hy
      exact hy
    · intro h
      have ht : 0 ≤ t := (norm_nonneg y).trans h
      refine ⟨ht, ?_⟩
      rw [smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht,
        mul_one, Metric.mem_closedBall, dist_zero_right]
      exact h
  rw [this, csInf_Ici]

noncomputable def v : E := EuclideanSpace.single 0 1

lemma norm_v : ‖v‖ = 1 := by simp [v]

theorem disproof : ¬ (type_of% @OMA.S_mo_225832.main) := by
  intro h
  have hd := h 1 le_rfl (Metric.closedBall 0 1) 0
  have hfun : (fun y : E => sInf {t : ℝ | 0 ≤ t ∧ y ∈ t • convexHull ℝ (Metric.closedBall (0 : E) 1)})
      = fun y => ‖y‖ := funext f_eq
  rw [hfun] at hd
  have hl : DifferentiableAt ℝ (fun t : ℝ => t • v) 0 :=
    (differentiableAt_id.smul_const v)
  have hc : DifferentiableAt ℝ (fun t : ℝ => ‖t • v‖) 0 := by
    have hd' : DifferentiableAt ℝ (fun y : E => ‖y‖) ((0 : ℝ) • v) := by simpa using hd
    exact hd'.comp (0 : ℝ) hl
  have heq : (fun t : ℝ => ‖t • v‖) = fun t => |t| := by
    funext t; rw [norm_smul, norm_v, mul_one, Real.norm_eq_abs]
  rw [heq] at hc
  exact not_differentiableAt_abs_zero hc

end MO225832

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225832.main) := MO225832.disproof
