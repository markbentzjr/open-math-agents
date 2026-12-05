import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R1
-- Credit: @LordMike

/-!
The separable case. A countable dense set has closure the whole space, which is metrizable by
omega-monolithicity. A nonempty compact metrizable space is a continuous image of the Cantor
space (Hausdorff-Alexandroff, Mathlib: exists_nat_bool_continuous_surjective_of_compact), so it
has at most continuum many points.
-/

/-- A separable omega-monolithic space is metrizable: it is the closure of a countable set. -/
lemma OMA.R1FCHom16.metrizable_of_separable (X : Type) [TopologicalSpace X]
    [Homogeneous.CountablyMonolithicSpace X] [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  have := Homogeneous.CountablyMonolithicSpace.metrizable_of_closure_of_countable hsc
  let e : X ≃ₜ closure s :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hsd.closure_eq.symm)
  exact e.isEmbedding.metrizableSpace

open scoped Cardinal in
theorem OMA.solution : OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1.H1 := by
  intro X t _ _ _ _ _
  have := OMA.R1FCHom16.metrizable_of_separable X
  let := TopologicalSpace.metrizableSpaceMetric X
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  · obtain ⟨f, -, hf⟩ := exists_nat_bool_continuous_surjective_of_compact X
    calc #X ≤ #(ℕ → Bool) := Cardinal.mk_le_of_surjective hf
      _ = 𝔠 := by simp
