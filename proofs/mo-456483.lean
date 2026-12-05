import OMAStatements.S_mo_456483
import Mathlib

-- Credit: @jaredwilder
-- Explicit non-perfect cuboid witness found by exact Pythagorean-leg search.
open OMA.S_mo_456483
namespace MSLCuboid
noncomputable def c : ℝ := Real.sqrt 16893240000

theorem c_sq : c^2 = 16893240000 := Real.sq_sqrt (by norm_num)
theorem c_pos : 0 < c := Real.sqrt_pos.2 (by norm_num)

theorem d_sq (i : Fin 7) :
    (distances 63240 17591 c i)^2 =
      (![3999297600,309443281,16893240000,4308740881,20892537600,17202683281,21201980881] : Fin 7 → ℝ) i := by
  fin_cases i <;> norm_num [distances,c_sq,Real.sq_sqrt,show 0 ≤ c^2 by positivity]

theorem d_nonneg (i : Fin 7) : 0 ≤ distances 63240 17591 c i := by
  fin_cases i <;> simp [distances,c_pos.le]

theorem d_inj : Function.Injective (distances 63240 17591 c) := by
  intro i j h
  have hs := congrArg (fun z : ℝ => z^2) h
  change (distances 63240 17591 c i)^2 = (distances 63240 17591 c j)^2 at hs
  rw [d_sq,d_sq] at hs
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ] at hs

theorem d_integer (i : Fin 7) (hi : i ≠ 2) (hj : i ≠ 4) :
    isInteger (distances 63240 17591 c i) := by
  fin_cases i
  · exact ⟨63240,by norm_num [distances]⟩
  · exact ⟨17591,by norm_num [distances]⟩
  · contradiction
  · refine ⟨65641,?_⟩
    change distances 63240 17591 c 3 = (65641:ℝ)
    have hs := d_sq 3
    change (distances 63240 17591 c 3)^2 = 4308740881 at hs
    apply (sq_eq_sq₀ (d_nonneg 3) (by norm_num)).mp
    norm_num
    exact hs
  · contradiction
  · refine ⟨131159,?_⟩
    change distances 63240 17591 c 5 = (131159:ℝ)
    have hs := d_sq 5
    change (distances 63240 17591 c 5)^2 = 17202683281 at hs
    apply (sq_eq_sq₀ (d_nonneg 5) (by norm_num)).mp
    norm_num
    exact hs
  · refine ⟨145609,?_⟩
    change distances 63240 17591 c 6 = (145609:ℝ)
    have hs := d_sq 6
    change (distances 63240 17591 c 6)^2 = 21201980881 at hs
    apply (sq_eq_sq₀ (d_nonneg 6) (by norm_num)).mp
    norm_num
    exact hs

theorem d_product : isInteger (distances 63240 17591 c 2 * distances 63240 17591 c 4) := by
  refine ⟨18786768000,?_⟩
  have h2 := d_sq 2
  have h4 := d_sq 4
  change (distances 63240 17591 c 2)^2 = 16893240000 at h2
  change (distances 63240 17591 c 4)^2 = 20892537600 at h4
  have hh : (distances 63240 17591 c 2 * distances 63240 17591 c 4)^2 = (18786768000:ℝ)^2 := by
    rw [mul_pow,h2,h4]
    norm_num
  have hp : 0 ≤ distances 63240 17591 c 2 * distances 63240 17591 c 4 := mul_nonneg (d_nonneg 2) (d_nonneg 4)
  push_cast
  exact (sq_eq_sq₀ hp (by norm_num)).mp hh

end MSLCuboid
open MSLCuboid in
theorem OMA.solution : type_of% @OMA.S_mo_456483.main := by
  refine ⟨63240,17591,c,by norm_num,by norm_num,c_pos,d_inj,2,4,by decide,d_product,d_integer⟩
