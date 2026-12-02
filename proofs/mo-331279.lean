import OMAStatements.S_mo_331279

theorem OMA.solution : type_of% @OMA.S_mo_331279.main := by
  intro k hk a ha
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk4 : k ≤ 4 := (Finset.mem_Icc.mp hk).2
  have ha3 : a < 4 := Finset.mem_range.mp ha
  interval_cases k <;> interval_cases a <;> decide +kernel
