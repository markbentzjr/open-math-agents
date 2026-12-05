import OMAStatements.S_mo_352095

theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  fin_cases hn <;> decide +kernel
