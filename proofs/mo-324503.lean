import OMAStatements.S_mo_324503

theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n h1 h6
  interval_cases n <;> decide +kernel
