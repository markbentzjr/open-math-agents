import OMAStatements.S_mo_238897

-- Retains @ivillar's N = 1, k = 1/2 counterexample.
-- Taking real parts of the identity trace equation gives the impossible natural equation 2*d = 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238897.main) := by
  intro h
  obtain ⟨d, D, hD⟩ := h 1 (1 / 2) (by norm_num)
  have h1 := congrArg Complex.re (hD 1)
  norm_num [OMA.S_mo_238897.numCycles, Equiv.Perm.parts_partition] at h1
  have hd : 2 * d = 1 := by
    exact_mod_cast (show (2 : ℝ) * d = 1 by linarith)
  omega
