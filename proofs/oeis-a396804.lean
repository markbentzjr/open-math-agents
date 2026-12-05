import OMAStatements.S_oeis_a396804

-- Same counterexample as the first proof (n = 5, where the value is 41005); the kernel computes it.
open OMA.S_oeis_a396804

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396804.main) := by
  intro h
  obtain ⟨m, hm, hmod⟩ := h 5 (by decide)
  have h5 : a396804 5 = 41005 := by decide +kernel
  rw [h5] at hm
  have : m = 41005 := by exact_mod_cast hm.symm
  omega
