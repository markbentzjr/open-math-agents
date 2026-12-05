import OMAStatements.S_mo_264269
import Mathlib

namespace OMA.P_mo_264269

open Matrix OMA.S_mo_264269

/-- The counterexample: on the pair (c, d) of quaternions it is (i c, - d i). -/
def J : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun x := ![-x 1, x 0, -x 3, x 2, x 5, -x 4, -x 7, x 6]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp

lemma J_apply (x : Fin 8 → ℝ) : J x = ![-x 1, x 0, -x 3, x 2, x 5, -x 4, -x 7, x 6] := rfl

lemma J_orth (x y : Fin 8 → ℝ) : J x ⬝ᵥ J y = x ⬝ᵥ y := by
  simp only [J_apply, dotProduct, Fin.sum_univ_eight]
  simp
  ring

lemma J_angle (x : Fin 8 → ℝ) : J x ⬝ᵥ x = 0 * (x ⬝ᵥ x) := by
  simp only [J_apply, dotProduct, Fin.sum_univ_eight]
  simp
  ring

end OMA.P_mo_264269

open Matrix OMA.S_mo_264269 OMA.P_mo_264269 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264269.main) := by
  intro h
  obtain ⟨u, -, hu | hu⟩ := h J J_orth ⟨0, J_angle⟩
  · have h0 := hu (Pi.single 0 1)
    have h2 := hu (Pi.single 2 1)
    have a1 := congrFun h0 1
    have a3 := congrFun h2 3
    simp [J_apply, omul, ofPair, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at a1 a3
    simp [toPair] at a1 a3
    linarith
  · have h0 := hu (Pi.single 0 1)
    have h4 := hu (Pi.single 4 1)
    have a1 := congrFun h0 1
    have a5 := congrFun h4 5
    simp [J_apply, omul, ofPair, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at a1 a5
    simp [toPair] at a1 a5
    linarith
