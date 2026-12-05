import OMAStatements.S_oeis_a321534

open OMA.S_oeis_a321534

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321534.main) := by
  intro h
  have hh := h 4 (by decide)
  have hc : A321532 4 = 12 := by decide +kernel
  have ho : A321534 4 = 2 := by decide +kernel
  norm_num [hc, ho] at hh