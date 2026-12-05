import OMAStatements.S_mo_80267
import Mathlib

namespace OMA.P_mo_80267

open OMA.S_mo_80267

/-- A strategy for an interval with at least two elements costs at least its left end. -/
lemma cost_ge_left (a b : ℕ) (t : Strategy) (h : Valid a b t) (hab : a < b) : a ≤ cost t := by
  cases t with
  | leaf => simp only [Valid] at h; omega
  | guess p lo hi =>
    simp only [Valid] at h
    simp only [cost]
    omega

/-- Every strategy for `[2, 4]` costs at least `3`. -/
lemma cost_ge_24 (t : Strategy) (h : Valid 2 4 t) : 3 ≤ cost t := by
  cases t with
  | leaf => simp only [Valid] at h; omega
  | guess q lo hi =>
    simp only [Valid] at h
    obtain ⟨h1, h2, hlo, hhi⟩ := h
    simp only [cost]
    have hq : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hq with rfl | rfl | rfl
    · have := cost_ge_left 3 4 hi hhi (by norm_num)
      omega
    · omega
    · omega

/-- Every strategy for `[1, 4]` costs at least `4`. -/
lemma cost_ge_14 (t : Strategy) (h : Valid 1 4 t) : 4 ≤ cost t := by
  cases t with
  | leaf => simp only [Valid] at h; omega
  | guess p lo hi =>
    simp only [Valid] at h
    obtain ⟨h1, h2, hlo, hhi⟩ := h
    simp only [cost]
    have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hp with rfl | rfl | rfl | rfl
    · have := cost_ge_24 hi hhi
      omega
    · have := cost_ge_left 3 4 hi hhi (by norm_num)
      omega
    · have := cost_ge_left 1 2 lo hlo (by norm_num)
      omega
    · omega

/-- First guess 1, then 3. -/
def t1 : Strategy := .guess 1 .leaf (.guess 3 .leaf .leaf)

/-- First guess 3, then 1. -/
def t2 : Strategy := .guess 3 (.guess 1 .leaf .leaf) .leaf

lemma t1_opt : IsOptimal 4 t1 := by
  refine ⟨?_, fun t' ht' => ?_⟩
  · simp [t1, Valid]
  · have := cost_ge_14 t' ht'
    simpa [t1, cost] using this

lemma t2_opt : IsOptimal 4 t2 := by
  refine ⟨?_, fun t' ht' => ?_⟩
  · simp [t2, Valid]
  · have := cost_ge_14 t' ht'
    simpa [t2, cost] using this

end OMA.P_mo_80267

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80267.main) := by
  intro h
  have := h 4 OMA.P_mo_80267.t1 OMA.P_mo_80267.t2 OMA.P_mo_80267.t1_opt OMA.P_mo_80267.t2_opt
  simp [OMA.P_mo_80267.t1, OMA.P_mo_80267.t2, OMA.S_mo_80267.root] at this
