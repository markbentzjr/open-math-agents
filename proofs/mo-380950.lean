import OMAStatements.S_mo_380950
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380950.main) := fun h => by
  obtain ⟨x, y, z, m, n, e, p⟩ := h 1 1 1
  obtain rfl : z = -(x + y) := by omega
  induction' q : m.natAbs using Nat.strongRec with k I generalizing x y m
  rcases x.even_or_odd' with ⟨a, rfl | rfl⟩ <;> rcases y.even_or_odd' with ⟨b, rfl | rfl⟩ <;>
    rcases m.even_or_odd' with ⟨c, rfl | rfl⟩ <;>
    (first | refine I _ ?_ a b c ?_ (by linarith) ?_ rfl | ring_nf at e) <;> omega
