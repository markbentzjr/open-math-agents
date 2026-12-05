import OMAStatements.S_mo_324822

open SimpleGraph

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324822.main) := by
  intro h
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  obtain ⟨coefficients, hcoeff⟩ := h 1 1 ⊥ hconn
  have hG := hcoeff ⊥
  have hadj : OMA.S_mo_324822.adjacency (⊥ : SimpleGraph (Fin 1)) = 0 := by
    ext u v
    simp [OMA.S_mo_324822.adjacency]
  have hstat : OMA.S_mo_324822.statistic coefficients (⊥ : SimpleGraph (Fin 1)) = 0 := by
    simp [OMA.S_mo_324822.statistic, hadj]
  have hpos : 0 < (⊥ : SimpleGraph (Fin 1)).copyCount (⊥ : SimpleGraph (Fin 1)) :=
    SimpleGraph.copyCount_pos.mpr ⟨Copy.id ⊥⟩
  rw [hstat] at hG
  have hzero : (⊥ : SimpleGraph (Fin 1)).copyCount (⊥ : SimpleGraph (Fin 1)) = 0 := by
    exact_mod_cast hG
  omega
