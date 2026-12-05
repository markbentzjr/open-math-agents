import OMAStatements.S_mo_163276

open Set OMA.S_mo_163276

private def twoSections : Presheaf Bool where
  obj U := (U = univ) → Bool
  res i f h := f (eq_univ_of_univ_subset (h ▸ i))
  res_id _ := rfl
  res_comp _ _ _ := rfl

private def pointed (p : Bool) : TopologicalSpace Bool where
  IsOpen U := p ∈ U → U = univ
  isOpen_univ _ := rfl
  isOpen_inter U V hU hV h := by rw [hU h.1, hV h.2, inter_self]
  isOpen_sUnion C hC hp := by
    obtain ⟨U, hU, hp⟩ := hp
    apply eq_univ_of_univ_subset
    simpa [hC U hU hp] using (subset_sUnion_of_mem hU : U ⊆ ⋃₀ C)

private theorem pointedSheaf (p : Bool) : SheafOn twoSections (pointed p) := by
  intro C hC s _
  by_cases hf : univ ∈ C
  · have hu : ⋃₀ C = univ := eq_univ_of_univ_subset (subset_sUnion_of_mem hf)
    let topMember : C := ⟨univ, hf⟩
    refine ⟨fun _ => s topMember rfl, ?_, ?_⟩
    · intro V
      funext h
      have he : V = topMember := Subtype.ext h
      subst V
      rfl
    · intro b hb
      funext h
      exact congrFun (hb topMember) rfl
  · have hu : ⋃₀ C ≠ univ := by
      intro he
      have hp : p ∈ ⋃₀ C := he ▸ mem_univ _
      obtain ⟨V, hv, hp⟩ := hp
      exact hf (hC V hv hp ▸ hv)
    refine ⟨fun _ => false, ?_, ?_⟩
    · intro V
      funext h
      exact (hf (h ▸ V.property)).elim
    · intro b _
      funext h
      exact (hu h).elim

private theorem sep_of_sheaf {X : Type} {Q : Presheaf.{0,0} X} {t}
    (h : SheafOn Q t) : SeparatedOn Q t := by
  intro C ho s hm a b ha hb
  obtain ⟨z, _, hz⟩ := h C ho s hm
  exact (hz a ha).trans (hz b hb).symm

private theorem notSeparated : ¬ SeparatedOn twoSections (pointed true ⊓ pointed false) := by
  let C : Set (Set Bool) := {U | ∃ x : Bool, U = {x}}
  have ho : ∀ U ∈ C, (pointed true ⊓ pointed false).IsOpen U := by
    rintro U ⟨x, rfl⟩
    cases x
    · apply (inf_le_left : pointed true ⊓ pointed false ≤ pointed true)
      intro h
      simp at h
    · apply (inf_le_right : pointed true ⊓ pointed false ≤ pointed false)
      intro h
      simp at h
  have hu : ⋃₀ C = univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨{x}, ⟨x, rfl⟩, rfl⟩
  have hn (V : C) : V.val ≠ univ := by
    obtain ⟨x, hx⟩ := V.property
    rw [hx]
    intro e
    have hh : (!x) ∈ ({x} : Set Bool) := e ▸ mem_univ _
    cases x <;> simp at hh
  let s : (V : C) → twoSections.obj V.val := fun _ _ => false
  have matchS : Matching twoSections C s := fun _ _ => rfl
  have ha (x : Bool) : Glues twoSections C s (fun _ => x) := by
    intro V
    funext h
    exact (hn V h).elim
  intro hs
  have e := hs C ho s matchS _ _ (ha true) (ha false)
  exact Bool.noConfusion (congrFun e hu)

theorem OMA.solution : type_of% @OMA.S_mo_163276.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Q t r
    constructor
    · intro ht _ C hC
      exact ht C (fun V hv => (hC V hv).1)
    · intro ht _ C hC
      exact ht C (fun V hv => (hC V hv).1)
  · intro h
    exact notSeparated (sep_of_sheaf (h _ _ _ _ (pointedSheaf true) (pointedSheaf false)))
  · intro h
    exact notSeparated (h _ _ _ _ (sep_of_sheaf (pointedSheaf true))
      (sep_of_sheaf (pointedSheaf false)))
