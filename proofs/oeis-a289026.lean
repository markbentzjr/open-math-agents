import OMAStatements.S_oeis_a289026
import Mathlib

namespace OMA.S_oeis_a289026

lemma aval : a 1 = 1 := by
  have hp : W 0 = 0 := by decide +kernel
  have := Nat.nth_zero_of_zero (p := fun i => W i = 0) hp
  unfold a
  simp [this]

end OMA.S_oeis_a289026

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289026.main) := by
  intro h
  have h1 := h.2 1 (by norm_num)
  rw [OMA.S_oeis_a289026.aval] at h1
  have h2 := h1.2
  push_cast at h2
  linarith
