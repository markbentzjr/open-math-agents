import OMAStatements.S_mo_452591

/-!
The 84-by-84 square from jvvk's MathOverflow answer has nine tiles, each
of width plus height 65. Divide all coordinates by 84.

Source: https://mathoverflow.net/a/515772
-/

namespace MO452591

open OMA.S_mo_452591

private def x₀ : Fin 9 → ℚ :=
  ![0, 15 / 84, 36 / 84, 36 / 84, 74 / 84, 15 / 84, 0, 31 / 84, 31 / 84]

private def x₁ : Fin 9 → ℚ :=
  ![15 / 84, 36 / 84, 1, 74 / 84, 1, 74 / 84, 31 / 84, 74 / 84, 1]

private def y₀ : Fin 9 → ℚ :=
  ![0, 0, 0, 17 / 84, 17 / 84, 44 / 84, 50 / 84, 50 / 84, 72 / 84]

private def y₁ : Fin 9 → ℚ :=
  ![50 / 84, 44 / 84, 17 / 84, 44 / 84, 72 / 84, 50 / 84, 1, 72 / 84, 1]

private theorem dissection : IsDissection x₀ x₁ y₀ y₁ := by
  unfold IsDissection
  decide +kernel

private theorem add_eq (r : Fin 9) : (x₁ r - x₀ r) + (y₁ r - y₀ r) = 65 / 84 := by
  revert r
  decide +kernel

private theorem area_ne : ∀ r s, r ≠ s →
    (x₁ r - x₀ r) * (y₁ r - y₀ r) ≠ (x₁ s - x₀ s) * (y₁ s - y₀ s) := by
  decide +kernel

end MO452591

theorem OMA.disproof : ¬(type_of% @OMA.S_mo_452591.main) := by
  intro h
  exact h ⟨9, by decide, MO452591.x₀, MO452591.x₁, MO452591.y₀, MO452591.y₁,
    MO452591.dissection, fun r s => (MO452591.add_eq r).trans (MO452591.add_eq s).symm,
    MO452591.area_ne⟩
