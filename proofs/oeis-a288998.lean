import OMAStatements.S_oeis_a288998
import Mathlib

namespace OMA.S_oeis_a288998

lemma aval : a 1 = 1 := by
  simpa [a] using Nat.nth_zero_of_zero (p := fun i => W i = 0) (by decide +kernel)

end OMA.S_oeis_a288998

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288998.main) := by
  intro h
  have h2 := (h.2 1 (by norm_num)).2.1
  rw [OMA.S_oeis_a288998.aval] at h2
  push_cast at h2
  linarith
