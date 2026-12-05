import OMAStatements.S_oeis_a304321

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a304321.main := by
  intro n
  unfold OMA.S_oeis_a304321.a
  by_cases h : n - 1 < OMA.S_oeis_a304321.rowTable.length
  · rw [List.getD_eq_getElem _ _ h]
    have hpos : ∀ x ∈ OMA.S_oeis_a304321.rowTable, 0 < x := by decide
    exact hpos _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    norm_num
