import OMAReductions.R_Homogeneous_homogeneousSpace_exists_surjective_R1
-- Credit: @LordMike

/-!
The metrizable case. The empty space is its own homogeneous preimage. Otherwise the
Hausdorff-Alexandroff theorem (Mathlib: exists_nat_bool_continuous_surjective_of_compact) maps
the Cantor space onto X, and the Cantor space is homogeneous by coordinate flips.
-/

/-- The Cantor space is homogeneous: flip the coordinates where two points differ. -/
lemma OMA.R1FCHom14.cantor_homogeneous : Homogeneous.HomogeneousSpace (ℕ → Bool) := by
  refine ⟨fun x y => ?_⟩
  let g : (ℕ → Bool) → (ℕ → Bool) := fun z i => xor (z i) (xor (x i) (y i))
  have hg : Continuous g :=
    continuous_pi fun i =>
      (continuous_of_discreteTopology (f := fun b : Bool => xor b (xor (x i) (y i)))).comp
        (continuous_apply i)
  have hinv : Function.Involutive g := by
    intro z
    funext i
    simp only [g]
    cases z i <;> cases x i <;> cases y i <;> rfl
  refine ⟨⟨hinv.toPerm g, hg, hg⟩, ?_⟩
  funext i
  change xor (x i) (xor (x i) (y i)) = y i
  cases x i <;> cases y i <;> rfl

theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1.H1 := by
  intro X t h3 h4 h5
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨Empty, inferInstance, inferInstance, inferInstance, ⟨fun x => x.elim⟩,
      fun e => e.elim, continuous_of_discreteTopology, fun x => (IsEmpty.false x).elim⟩
  · let := TopologicalSpace.metrizableSpaceMetric X
    obtain ⟨f, hf, hs⟩ := exists_nat_bool_continuous_surjective_of_compact X
    exact ⟨ℕ → Bool, inferInstance, inferInstance, inferInstance,
      OMA.R1FCHom14.cantor_homogeneous, f, hf, hs⟩
