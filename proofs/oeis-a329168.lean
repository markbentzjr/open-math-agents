import OMAStatements.S_oeis_a329168
import Mathlib

namespace OMA.P_oeis_a329168

/-- The primes of the counterexample chain for k = 8. -/
def p (i : ℕ) : ℕ := if i = 1 then 13 else if i = 2 then 29 else 37

/-- The products of the counterexample chain for k = 8. -/
def f (i : ℕ) : ℕ := if i = 1 then 13 else if i = 2 then 377 else 13949

end OMA.P_oeis_a329168

open OMA.P_oeis_a329168 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329168.main) := by
  intro h
  have h3 := h 8 (by norm_num) 3 p f (by simp [p, f]) (by norm_num [p])
    (by norm_num [p]) (by
      intro i h1 h2
      interval_cases i
      · refine ⟨by norm_num [p], ?_, by norm_num [p], by norm_num [p, f]⟩
        norm_num [p, f]
      · refine ⟨by norm_num [p], ?_, by norm_num [p], by norm_num [p, f]⟩
        norm_num [p, f]
        decide +kernel) 3 (by norm_num) (by norm_num)
  have e : f 3 = 13949 := by simp [f]
  rw [e] at h3
  revert h3
  decide +kernel
