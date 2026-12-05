import OMAStatements.S_mo_160389
import Mathlib
open Finset OMA.S_mo_160389
-- Golfed: for a = (1,1,3) every representable value is a multiple of 5, so no largest gap exists.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160389.main) := fun h => by
  obtain ⟨k, -, hk⟩ := h ![1, 1, 3] (by decide) (by decide) ⟨2, by decide⟩
  have := hk (5 * k + 1) fun ⟨w, hw⟩ => by
    have : ∑ i, ∑ σ, w σ * ![1, 1, 3] (σ i) = 3 * (5 * k + 1) := by simp [hw]
    rw [sum_comm] at this
    simp_rw [← mul_sum, Equiv.sum_comp, show ∑ i, ![1, 1, 3] i = 5 by decide, ← sum_mul] at this
    omega
  omega
