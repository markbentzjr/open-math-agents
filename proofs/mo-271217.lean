import OMAStatements.S_mo_271217
import Mathlib

open OMA.S_mo_271217

theorem OMA.AY271217.f1 (x : ℚ) (hx : x ≠ 0) : ffd 1 x = 2 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring
theorem OMA.AY271217.f2 (x : ℚ) (hx : x ≠ 0) : ffd 2 x = -2 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring
theorem OMA.AY271217.f3 (x : ℚ) (hx : x ≠ 0) : ffd 3 x = 2 * x ^ 2 + 4 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring
theorem OMA.AY271217.f4 (x : ℚ) (hx : x ≠ 0) : ffd 4 x = -12 * x ^ 2 - 12 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring
theorem OMA.AY271217.f5 (x : ℚ) (hx : x ≠ 0) : ffd 5 x = 2 * x ^ 4 + 70 * x ^ 2 + 48 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring
theorem OMA.AY271217.f6 (x : ℚ) (hx : x ≠ 0) : ffd 6 x = -30 * x ^ 4 - 450 * x ^ 2 - 240 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_271217.main := by
  intro n h1 h3 x hx
  interval_cases n
  · simp [OMA.AY271217.f1, OMA.AY271217.f2, hx]
  · have e : ∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, ((x j) ^ 2 - (x i) ^ 2) = x 1 ^ 2 - x 0 ^ 2 := by
      rw [Fin.prod_univ_two]
      have a : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have b : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      rw [a, b]; simp
    rw [e]
    simp [Matrix.det_fin_two, OMA.AY271217.f1, OMA.AY271217.f2, OMA.AY271217.f3,
      OMA.AY271217.f4, hx]
    constructor <;> ring
  · have e : ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, ((x j) ^ 2 - (x i) ^ 2) =
        (x 1 ^ 2 - x 0 ^ 2) * (x 2 ^ 2 - x 0 ^ 2) * (x 2 ^ 2 - x 1 ^ 2) := by
      rw [Fin.prod_univ_three]
      have a : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
      have b : Finset.Ioi (1 : Fin 3) = {2} := by decide
      have c : Finset.Ioi (2 : Fin 3) = ∅ := by decide
      rw [a, b, c]; simp
    rw [e]
    simp [Matrix.det_fin_three, OMA.AY271217.f1, OMA.AY271217.f2, OMA.AY271217.f3,
      OMA.AY271217.f4, OMA.AY271217.f5, OMA.AY271217.f6, hx, Nat.factorial]
    constructor <;> ring
