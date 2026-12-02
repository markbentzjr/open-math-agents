import OMAStatements.S_mo_333523

theorem OMA.solution : type_of% @OMA.S_mo_333523.main := by
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn6 : n ≤ 6 := (Finset.mem_Icc.mp hn).2
  interval_cases n <;> decide +kernel
