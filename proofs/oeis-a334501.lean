import OMAStatements.S_oeis_a334501

/- kinoyu-ai published the width classification and recurrence counterexamples at widths
   10 and 11 on 27 November 2026: https://github.com/kinoyu-ai/rule190-period.
   In the registered conjunction, the coefficient at width 10 already contradicts
   the recurrence at that same width. -/

open OMA.S_oeis_a334501 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334501.main) := by
  intro h
  have coefficient := h.1 10
  have recurrenceAtTen := h.2 10 (by decide)
  change (a 10 : Int) - 2 * (a 6 : Int) + (a 2 : Int) = -1 at coefficient
  change (a 10 : Int) = 2 * (a 6 : Int) - (a 2 : Int) at recurrenceAtTen
  omega
