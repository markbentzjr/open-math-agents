import OMAStatements.S_oeis_a374192

-- Credit: @anthill24

open OMA.S_oeis_a374192

theorem OMA.solution : type_of% @OMA.S_oeis_a374192.main := by
  have lift {n} : ReachesCycle (step n) → ReachesCycle n := fun ⟨k, h⟩ => ⟨k + 1, h⟩
  intro n
  induction n using Nat.strongRecOn
  rename_i n ih
  intro hn
  by_cases h : n < 4
  · refine ⟨n / 2, ?_⟩
    interval_cases n <;> decide
  · repeat' first
    | (apply ih <;> omega)
    | (apply lift; unfold step; split_ifs)
