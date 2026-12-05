import OMAStatements.S_oeis_a289072
import Mathlib

open OMA.S_oeis_a289072

lemma aval : a 1 = 1 := by
  unfold a
  simp [Nat.nth_zero_of_zero (p := fun i => W i = 0) (by decide +kernel)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289072.main) := by
  intro h
  have h1 := h.2 1 (by norm_num)
  rw [aval] at h1
  push_cast at h1
  linarith [h1.2]
