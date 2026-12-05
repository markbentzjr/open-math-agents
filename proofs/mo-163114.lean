import OMAStatements.S_mo_163114

/-!
MathOverflow 163114: a three-element BCL algebra on `{0, 1, 2}` (constant `0`) in which
`0 * 1 = 0` and `1 * 2 = 0` but `0 * 2 = 1`, so the relation is not transitive. All three axioms
are checked by `decide`.
-/

-- Retains the original counterexample; related proof #25482 by @cclyles.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163114.main) := by
  intro h
  let T : Fin 3 → Fin 3 → Fin 3 := ![![0, 0, 1], ![1, 0, 0], ![1, 2, 0]]
  have := (h (Fin 3) T 0 (by constructor <;> decide)).2.2 0 1 2 rfl rfl
  revert this
  decide
