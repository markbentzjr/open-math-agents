import OMAStatements.S_oeis_a067433
import Mathlib

namespace OMA.A067433proof

open OMA.S_oeis_a067433

theorem a067433 : type_of% @OMA.S_oeis_a067433.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · exact ⟨0, by simp; omega⟩
    by_cases h3 : n % 3 = 0
    · obtain ⟨t, ht⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, show step n = n / 3 by simp [step, h3], ht]
    · obtain ⟨t, ht⟩ := ih (n / 3 + 1) (by omega) (by omega)
      refine ⟨t + 2, ?_⟩
      have h1 : step n = 3 * (n / 3 + 1) := by simp [step, h3]
      have h2 : step (3 * (n / 3 + 1)) = n / 3 + 1 := by
        simp only [step]; rw [if_pos (by omega)]; omega
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, h2, ht]

end OMA.A067433proof

theorem OMA.solution : type_of% @OMA.S_oeis_a067433.main := OMA.A067433proof.a067433
