import OMAStatements.S_mo_179651
import Mathlib

open OMA.S_mo_179651
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators

namespace SimplexSqrt

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def base : Mat := !![1,-1;-1,1]

lemma base_nonneg : 0 ≤ base := by
  let A : Mat := !![1,-1;0,0]
  have he : A.conjTranspose * A = base := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, base, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  rw [← he]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).nonneg

lemma value (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a+b=1) :
    sqrtTrace (![a,b] : Fin 2 → ℝ) = 2 * Real.sqrt (a*b/2) := by
  let r : ℝ := Real.sqrt (a*b/2)
  let B : Mat := r • base
  have hB : 0 ≤ B := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    exact (Matrix.nonneg_iff_posSemidef.mp base_nonneg).smul (by dsimp [r]; positivity)
  have hr : r^2 = a*b/2 := Real.sq_sqrt (by positivity)
  have he : B * B = covariance (![a,b] : Fin 2 → ℝ) := by
    have hb' : b = 1-a := by linarith
    rw [hb'] at hr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B,base,Matrix.mul_apply,Fin.sum_univ_two,covariance,
        Matrix.diagonal_apply,Matrix.vecMulVec_apply] <;> (try rw [hb']) <;> nlinarith
  rw [sqrtTrace, CFC.sqrt_unique he hB]
  change B.trace = 2*r
  simp [B, base, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

end SimplexSqrt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179651.main) := by
  intro h
  let x : Fin 2 → ℝ := ![1/4,3/4]
  let y : Fin 2 → ℝ := ![3/4,1/4]
  have hx : InSimplex x := by
    refine ⟨?_, by norm_num [x, Fin.sum_univ_two]⟩
    intro i
    fin_cases i <;> norm_num [x]
  have hy : InSimplex y := by
    refine ⟨?_, by norm_num [y, Fin.sum_univ_two]⟩
    intro i
    fin_cases i <;> norm_num [y]
  have hm : (1/2 : ℝ) • x + (1-1/2 : ℝ) • y = (![1/2,1/2] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [x,y]
  have hh := h 2 x y (1/2) hx hy (by norm_num) (by norm_num)
  rw [hm] at hh
  have hx0 : sqrtTrace x = 2 * Real.sqrt (3/32) := by
    norm_num [x, SimplexSqrt.value (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)]
  have hy0 : sqrtTrace y = 2 * Real.sqrt (3/32) := by
    norm_num [y, SimplexSqrt.value (3/4) (1/4) (by norm_num) (by norm_num) (by norm_num)]
  have hmid : sqrtTrace (![1/2,1/2] : Fin 2 → ℝ) = 2*Real.sqrt (1/8) := by
    have hv : (1/2 : ℝ)*(1/2)/2 = 1/8 := by norm_num
    rw [SimplexSqrt.value (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num), hv]
  have hd : (∑ i : Fin 2, (x i-y i)^2) = 1/2 := by norm_num [x,y,Fin.sum_univ_two]
  rw [hx0,hy0,hmid,hd] at hh
  have hl : (3/10 : ℝ) < Real.sqrt (3/32) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : Real.sqrt (1/8) < (9/25 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith