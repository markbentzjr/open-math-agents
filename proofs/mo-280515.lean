import OMAStatements.S_mo_280515
import Mathlib

namespace OMA.P280515

lemma six_dvd (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  have key : ((n ^ 3 - n : ℤ) : ZMod 6) = 0 := by
    push_cast
    generalize (n : ZMod 6) = a
    revert a
    decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 3 - n) 6).1 key

end OMA.P280515

theorem OMA.solution : type_of% @OMA.S_mo_280515.main := by
  intro n
  obtain ⟨m, hm⟩ := OMA.P280515.six_dvd n
  refine ⟨![n, -(m+1), -(m-1), m, m, 0, 0, 0, 0], ?_⟩
  simp [Fin.sum_univ_succ]
  linear_combination hm
