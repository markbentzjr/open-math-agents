import OMAStatements.S_oeis_a189117
import Mathlib

open OMA.S_oeis_a189117

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a189117.main) := by
  intro h
  have hinj : Function.Injective (fun n : ℕ => 2 ^ (n + 2)) := by
    intro a b he
    have he' := Nat.pow_right_injective (by decide : 2 ≤ 2) he
    omega
  have hi := Set.infinite_range_of_injective hinj
  apply hi
  apply (h 0).subset
  rintro m ⟨n, rfl⟩
  simp only [Set.mem_setOf_eq, consecutiveDiff, Nat.add_zero]
  have hp : isPerfectPower (2 ^ (n + 2)) := by
    exact ⟨2, n+2, by omega, by omega, rfl⟩
  exact ⟨hp, hp, by omega⟩