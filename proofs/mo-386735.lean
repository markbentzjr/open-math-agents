import OMAStatements.S_mo_386735

open OMA.S_mo_386735

theorem OMA.solution : type_of% @OMA.S_mo_386735.main := by
  classical
  let codes (G : Graph) := Finset.univ.image (rows G)
  have hn (G : Graph) : (codes G).Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨Equiv.refl _, Finset.mem_univ _, rfl⟩⟩
  let name (G : Graph) := (codes G).min' (hn G)
  have least (G : Graph) : IsLeast (Set.range (rows G)) (name G) := by
    constructor
    · have h := Finset.min'_mem (codes G) (hn G)
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
      exact ⟨e, he⟩
    · rintro _ ⟨e,rfl⟩
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
  refine ⟨name, fun G _ => least G, ?_⟩
  intro G H _ _
  constructor
  · intro he
    obtain ⟨a,ha⟩ := (least G).1
    obtain ⟨b,hb⟩ := (least H).1
    have hs := ha.trans (he.trans hb.symm)
    refine ⟨{ toEquiv := a.symm.trans b, map_rel_iff' := ?_ }⟩
    intro x y
    have hrow := congrFun (List.ofFn_injective hs) (a.symm x)
    have hbit := congrFun (List.ofFn_injective hrow) (a.symm y)
    simpa using hbit.symm
  · rintro ⟨e⟩
    have shift (a : Equiv.Perm (Fin 40)) :
        rows H (a.trans e.toEquiv) = rows G a := by
      unfold rows
      simp [e.map_rel_iff]
    have same : Set.range (rows G) = Set.range (rows H) := by
      ext m
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a.trans e.toEquiv, shift a⟩
      · rintro ⟨b,rfl⟩
        refine ⟨b.trans e.symm.toEquiv, ?_⟩
        unfold rows
        simp [e.symm.map_rel_iff]
    have hG := least G
    rw [same] at hG
    exact hG.unique (least H)
