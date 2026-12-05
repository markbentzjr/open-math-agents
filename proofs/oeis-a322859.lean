import OMAStatements.S_oeis_a322859

open OMA.S_oeis_a322859

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322859.main) := by
  exact fun h => absurd ((h.2.1 4 (by decide)).2) (by decide +kernel)
