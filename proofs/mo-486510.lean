import OMAStatements.S_mo_486510

-- Counterexample to the published sign equality: s=5, uc=1, nL=1, nR=2.
-- Source: https://mathoverflow.net/questions/486510
-- Credit: @jaredwilder
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486510.main) := by
  intro h
  have specialization := h 5 1 1 2
  revert specialization
  decide +kernel
