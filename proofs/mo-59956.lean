import OMAStatements.S_mo_59956
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59956.main) := by
  intro hmain
  obtain ⟨c, hc⟩ := hmain 2 2 le_rfl (by omega)
  let P : ℤ[X] := C 2 * X ^ 2
  have hdeg : P.natDegree = 2 := by
    simp only [P]
    rw [natDegree_C_mul (by norm_num : (2 : ℤ) ≠ 0), natDegree_X_pow]
  obtain ⟨j, _, hj⟩ := hc P hdeg 0
  have heven : ∃ k : ℤ, 0 + (j : ℤ) + 1 ≤ 2 * k ∧ 2 * k ≤ 0 + (j : ℤ) + 2 := by
    refine ⟨((j : ℤ) + 2) / 2, ?_, ?_⟩ <;> omega
  obtain ⟨k, hk1, hk2⟩ := heven
  have hirr := hj (2 * k) hk1 hk2
  have hfac : P - C (2 * k) = C 2 * (X ^ 2 - C k) := by
    simp only [P, map_mul, map_ofNat]
    ring
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h2 | hq
  · have h2' : IsUnit (2 : ℤ) := isUnit_C.mp h2
    rw [Int.isUnit_iff] at h2'
    omega
  · have hdegq : (X ^ 2 - C k : ℤ[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · rw [natDegree_C, natDegree_X_pow]; omega
    have hdeg0 := natDegree_eq_zero_of_isUnit hq
    omega
