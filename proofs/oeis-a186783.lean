import OMAStatements.S_oeis_a186783

open OMA.S_oeis_a186783 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a186783.main) := by
  intro h
  have hmax : ∃ g : Equiv.Perm (Fin 4), len g = a 4 := by
    obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup
      (s := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) (f := len)
      ⟨1, Finset.mem_univ _⟩
    exact ⟨g, hg.symm⟩
  obtain ⟨g, hg⟩ := hmax
  have hh := ((h.2.2.2.2 4 (by decide) g).mp hg) (2 : Fin 4)
  have hb := (g (2 : Fin 4)).isLt
  norm_num at hh
  omega