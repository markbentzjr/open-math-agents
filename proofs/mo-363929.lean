import OMAStatements.S_mo_363929
import Mathlib

namespace OMA.P_mo_363929

open OMA.S_mo_363929

/-- The Lee norm pairs of `y^2 = x^3 + 168` over `ZMod 23`. -/
def L23 : Finset (ℕ × ℕ) :=
  {(1, 10), (1, 11), (3, 7), (4, 5), (4, 9), (6, 4), (7, 3), (8, 1), (8, 6), (9, 0), (10, 8),
    (11, 2)}

/-- The Lee norm pairs of `y^2 = x^3 + 168` over `ZMod 29`. -/
def L29 : Finset (ℕ × ℕ) :=
  {(0, 9), (1, 13), (1, 14), (3, 5), (4, 0), (6, 6), (7, 12), (8, 2), (8, 10), (10, 3), (11, 7),
    (12, 8), (13, 1), (13, 4), (14, 11)}

lemma mem23 : ∀ x y : ZMod 23, y ^ 2 = x ^ 3 + 7 → (leeNorm x, leeNorm y) ∈ L23 := by
  decide

lemma mem29 : ∀ x y : ZMod 29, y ^ 2 = x ^ 3 + 23 → (leeNorm x, leeNorm y) ∈ L29 := by
  decide

lemma disj : ∀ v ∈ L23, v ∉ L29 := by
  decide

lemma cast23 : ((168 : ℤ) : ZMod 23) = 7 := by
  decide

lemma cast29 : ((168 : ℤ) : ZMod 29) = 23 := by
  decide

lemma S_disjoint : Disjoint (S 0 168 23) (S 0 168 29) := by
  rw [Set.disjoint_left]
  rintro v ⟨x, y, hxy, rfl⟩ ⟨x', y', hxy', hv⟩
  rw [cast23] at hxy
  rw [cast29] at hxy'
  simp only [Int.cast_zero, zero_mul, add_zero] at hxy hxy'
  have h1 := mem23 x y hxy
  have h2 := mem29 x' y' hxy'
  rw [← hv] at h2
  exact disj _ h1 h2

end OMA.P_mo_363929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363929.main) := by
  intro h
  have := h 0 168 (by norm_num) 23 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) OMA.P_mo_363929.S_disjoint 1 13 (by norm_num)
  norm_num at this
