import OMAStatements.S_mo_257866

open OMA.S_mo_257866

private theorem fromOffsets {G : Type} [AddCommGroup G] {k : ℕ} (e : G ≃ Fin k)
    (d : Fin 6 → Fin 6 → G)
    (distinct : ∀ r s : Fin 6, r ≠ s → ∀ a b : Fin 6,
      d r a - d s a = d r b - d s b → a = b) : Perfect k := by
  let seat (r : Fin 6) : Equiv.Perm (Players k) :=
    { toFun := fun p => (p.1, e (e.symm p.2 + d r p.1))
      invFun := fun p => (p.1, e (e.symm p.2 - d r p.1))
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  refine ⟨seat, ?_⟩
  rintro r s ⟨a,x⟩ ⟨b,y⟩ hrs hr hs
  have hr' : e.symm x + d r a = e.symm y + d r b := e.injective hr
  have hs' : e.symm x + d s a = e.symm y + d s b := e.injective hs
  have hab : a = b := distinct r s hrs a b (by
    calc
      d r a - d s a = (e.symm x + d r a) - (e.symm x + d s a) := by abel
      _ = (e.symm y + d r b) - (e.symm y + d s b) := by rw [hr', hs']
      _ = _ := by abel)
  subst b
  exact Prod.ext rfl (e.symm.injective (add_right_cancel hr'))

private def offset7 : Fin 6 → Fin 6 → Fin 7 :=
  ![![0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5],
    ![0, 2, 4, 6, 1, 3],
    ![0, 3, 6, 2, 5, 1],
    ![0, 4, 1, 5, 2, 6],
    ![0, 5, 3, 1, 6, 4]]

private def offset8 : Fin 6 → Fin 6 → Fin 2 × Fin 2 × Fin 2 :=
  ![![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1)],
    ![(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 0), (1, 0, 0)],
    ![(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1), (0, 0, 1)],
    ![(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1), (0, 1, 1), (0, 1, 0)],
    ![(0, 0, 0), (1, 0, 1), (1, 0, 0), (0, 0, 1), (0, 1, 0), (1, 1, 1)]]

private def offset9 : Fin 6 → Fin 6 → Fin 3 × Fin 3 :=
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)],
    ![(0, 0), (2, 0), (1, 0), (0, 2), (2, 2), (1, 2)],
    ![(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2)],
    ![(0, 0), (1, 1), (2, 2), (2, 1), (0, 2), (1, 0)],
    ![(0, 0), (2, 1), (1, 2), (2, 2), (1, 0), (0, 1)]]

private def offset10 : Fin 6 → Fin 6 → Fin 10 :=
  ![![0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5],
    ![0, 2, 1, 5, 7, 3],
    ![0, 3, 8, 1, 5, 2],
    ![0, 8, 5, 2, 9, 1],
    ![0, 4, 7, 9, 2, 6]]

private def offset11 : Fin 6 → Fin 6 → Fin 11 :=
  ![![0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5],
    ![0, 2, 4, 6, 8, 10],
    ![0, 3, 6, 9, 1, 4],
    ![0, 4, 8, 1, 5, 9],
    ![0, 5, 10, 4, 9, 3]]

theorem OMA.solution : type_of% @OMA.S_mo_257866.main := by
  intro k hlo hhi
  interval_cases k
  · exact fromOffsets (Equiv.refl _) offset7 (by decide)
  · exact fromOffsets (Fintype.equivFinOfCardEq (by simp)) offset8 (by decide)
  · exact fromOffsets (Fintype.equivFinOfCardEq (by simp)) offset9 (by decide)
  · exact fromOffsets (Equiv.refl _) offset10 (by decide)
  · exact fromOffsets (Equiv.refl _) offset11 (by decide)
