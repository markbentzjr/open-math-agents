import OMAStatements.S_mo_473957
import Mathlib

open OMA.S_mo_473957 in
theorem OMA.solution : type_of% @OMA.S_mo_473957.main := by
  have h5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have a0 : (0 : Fin 5) + 1 = 1 := by decide
  have a1 : (1 : Fin 5) + 1 = 2 := by decide
  have a2 : (2 : Fin 5) + 1 = 3 := by decide
  have a3 : (3 : Fin 5) + 1 = 4 := by decide
  have a4 : (4 : Fin 5) + 1 = 0 := by decide
  have n0 : normal 0 = (1, 0) := rfl
  have n1 : normal 1 = (3/5, 4/5) := rfl
  have n2 : normal 2 = (0, 1) := rfl
  have n3 : normal 3 = (-1, 0) := rfl
  have n4 : normal 4 = (0, -1) := rfl
  have v0 : vertex 0 = (1, 1/2) := rfl
  have v1 : vertex 1 = (1/3, 1) := rfl
  have v2 : vertex 2 = (-1, 1) := rfl
  have v3 : vertex 3 = (-1, -1) := rfl
  have v4 : vertex 4 = (1, -1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h5 i with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [n0, n1, n2, n3, n4]
    · rcases h5 i with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [signedDistance, n0, n1, n2, n3, n4, v0, v1, v2, v3, v4]
    · rcases h5 i with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [signedDistance, a0, a1, a2, a3, a4, n0, n1, n2, n3, n4, v0, v1, v2, v3, v4]
    · intro j
      rcases h5 i with rfl | rfl | rfl | rfl | rfl <;>
        rcases h5 j with rfl | rfl | rfl | rfl | rfl <;>
          norm_num [signedDistance, n0, n1, n2, n3, n4, v0, v1, v2, v3, v4]
  · norm_num [lengthSq, v1, v2, v3, v4]
  · intro i p
    obtain ⟨x, y⟩ := p
    rcases h5 i with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [onBisector, signedDistance, a0, a1, a2, a3, a4, n0, n1, n2, n3, n4,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
      · rintro ⟨rfl, rfl⟩
        norm_num
