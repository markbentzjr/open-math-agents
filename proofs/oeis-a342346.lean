import OMAStatements.S_oeis_a342346

-- Problem: oeis-a342346
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a342346.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a342346

namespace A342346

def previous : ℕ := 8408888888888888048
def witness : ℕ := 84080331866919511591966813308048

def previousDigits : List ℕ :=
  [8, 4, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 4, 8]

def witnessDigits : List ℕ :=
  [8, 4, 0, 8, 0, 3, 3, 1, 8, 6, 6, 9, 1, 9, 5, 1,
   1, 5, 9, 1, 9, 6, 6, 8, 1, 3, 3, 0, 8, 0, 4, 8]

theorem digits_previous : Nat.digits 10 previous = previousDigits := by
  change Nat.digits 10 (Nat.ofDigits 10 previousDigits) = previousDigits
  apply Nat.digits_ofDigits 10 (by decide) previousDigits
  · decide
  · intro h
    change (8 : ℕ) ≠ 0
    decide

theorem digits_witness : Nat.digits 10 witness = witnessDigits := by
  change Nat.digits 10 (Nat.ofDigits 10 witnessDigits) = witnessDigits
  apply Nat.digits_ofDigits 10 (by decide) witnessDigits
  · decide
  · intro h
    change (8 : ℕ) ≠ 0
    decide

theorem step_le_witness : step previous ≤ witness := by
  unfold step
  apply Nat.sInf_le
  refine ⟨by decide, by decide, ⟨9998982383751, by decide⟩, ?_, ?_⟩
  · unfold IsPal
    rw [digits_witness]
    decide
  · rw [digits_previous, digits_witness]
    decide

theorem eighth_step : a 8 = step (a 7) := by
  rfl

end A342346

open A342346

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342346.main) := by
  intro h
  have h₇ : a 7 = previous := (h 7 (by decide)).trans (by decide)
  have h₈ : witness < a 8 := by
    rw [h 8 (by decide)]
    decide
  have upper : a 8 ≤ witness := by
    rw [eighth_step, h₇]
    exact step_le_witness
  exact (Nat.not_lt_of_ge upper) h₈
