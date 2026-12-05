import OMAReductions.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1
-- Credit: @LordMike

/-!
The separable case. A countable dense set has closure the whole space, which is metrizable by
omega-monolithicity; metrizable spaces are first countable.
-/

/-- A separable omega-monolithic space is metrizable: it is the closure of a countable set. -/
lemma OMA.R1FCHom15.metrizable_of_separable (X : Type) [TopologicalSpace X]
    [Homogeneous.CountablyMonolithicSpace X] [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  have := Homogeneous.CountablyMonolithicSpace.metrizable_of_closure_of_countable hsc
  let e : X ≃ₜ closure s :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hsd.closure_eq.symm)
  exact e.isEmbedding.metrizableSpace

theorem OMA.solution :
    OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1.H1 := by
  intro X t _ _ _ _ _
  have := OMA.R1FCHom15.metrizable_of_separable X
  let := TopologicalSpace.metrizableSpaceMetric X
  infer_instance
