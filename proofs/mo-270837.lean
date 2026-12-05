import OMAStatements.S_mo_270837
import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix

namespace OMA.P_mo_270837

/-- Rotation of the plane by a right angle. -/
def U : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- Orthogonal projection onto the first coordinate axis. -/
def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

lemma U_star_mul : star U * U = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

lemma U_mul_star : U * star U = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

lemma P_mul : P * P = P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

lemma P_star : star P = P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.star_apply]

lemma UP_ne : U * P ≠ P * U := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [U, P, Matrix.mul_apply, Fin.sum_univ_two] at this

end OMA.P_mo_270837

open OMA.P_mo_270837 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270837.main) := by
  intro H
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
  have ha : e U ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, U_star_mul, map_one]
    · rw [← map_star, ← map_mul, U_mul_star, map_one]
  have hp : IsStarProjection (e P) := by
    refine ⟨?_, ?_⟩
    · show e P * e P = e P
      rw [← map_mul, P_mul]
    · show star (e P) = e P
      rw [← map_star, P_star]
  have h := H (EuclideanSpace ℂ (Fin 2)) (e U) (e P) hp
    (fun n => by
      rw [← star_pow, Unitary.mul_star_self_of_mem (pow_mem ha n), one_mul])
    (fun n => by
      rw [← star_pow, Unitary.star_mul_self_of_mem (pow_mem ha n), one_mul])
  rw [← map_mul, ← map_mul] at h
  exact UP_ne (e.injective h)
