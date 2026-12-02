import OMAStatements.S_mo_357963

open OMA.S_mo_357963

theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · intro n hn1 hn60
    interval_cases n <;> decide +kernel
