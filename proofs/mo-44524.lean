import OMAStatements.S_mo_44524
import Mathlib

namespace MO44524
open OMA.S_mo_44524

theorem tiling65 : IsTiling 6 5 [(0, 0, 3), (3, 0, 3), (0, 3, 2), (2, 3, 2), (4, 3, 2)] := by
  unfold IsTiling
  decide

theorem euclid65 : euclidCount 6 5 = 6 := by
  simp [euclidCount]

theorem disproof : ¬ (type_of% @OMA.S_mo_44524.main) := by
  intro h
  have h1 := h 6 5 (by norm_num) (by norm_num)
  rw [euclid65] at h1
  have h2 : minSquares 6 5 ≤ 5 := Nat.sInf_le ⟨_, tiling65, rfl⟩
  omega

end MO44524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44524.main) := MO44524.disproof
