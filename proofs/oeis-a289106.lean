import OMAStatements.S_oeis_a289106
import Mathlib

namespace OMA.S_oeis_a289106

lemma aval : a 4 = 17 := by
  unfold a
  rw [← show Nat.count (fun i => W i = 1) (17 - 1) = 4 - 1 by decide +kernel,
    Nat.nth_count (p := fun i => W i = 1) (show W (17 - 1) = 1 by decide +kernel)]

end OMA.S_oeis_a289106

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289106.main) := by
  intro h
  have h1 := h.2 4 (by norm_num)
  rw [OMA.S_oeis_a289106.aval] at h1
  have h2 := h1.2
  push_cast at h2
  norm_num at h2
