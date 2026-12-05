import OMAStatements.S_oeis_a336090

namespace OMA.P336090

open OMA.S_oeis_a336090

lemma a15 : a 15 = 0 := by
  decide

end OMA.P336090

open OMA.S_oeis_a336090 OMA.P336090 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336090.main) := by
  intro h
  have h15 := h 15 (le_refl 15)
  rw [a15] at h15
  exact absurd h15 (by norm_num)
