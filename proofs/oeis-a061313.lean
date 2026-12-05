import OMAStatements.S_oeis_a061313

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061313.main) := by
  intro h
  have he := h 1 (by decide)
  have hl : OMA.S_oeis_a061313.hirzSum
      (OMA.S_oeis_a061313.sbFrac 1).1 (OMA.S_oeis_a061313.sbFrac 1).2 = 1 := by
    decide +kernel
  omega