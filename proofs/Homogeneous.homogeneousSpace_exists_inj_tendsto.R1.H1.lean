import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1
-- Credit: @LordMike

/-!
The case with a point of countable character: by homogeneity every point has a countable
neighbourhood basis, an infinite compact space has a non-isolated point, a sequence in its
punctured neighbourhood filter converges to it, and an injective subsequence is extracted.
-/

open Filter Topology in
/-- A sequence tending to the cofinite filter has an injective subsequence. -/
lemma OMA.R1FCHom.exists_injective_subseq {X : Type} (s : ℕ → X)
    (hs : Tendsto s atTop cofinite) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ (s ∘ φ).Injective := by
  have hfreq : ∃ᶠ k in atTop, ∀ j < k, s j ≠ s k := by
    rw [frequently_atTop]
    intro N
    by_contra! hN
    have hmem : ∀ n, s n ∈ s '' Set.Iio N := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n < N
        · exact ⟨n, hn, rfl⟩
        · obtain ⟨j, hj, hjn⟩ := hN n (by omega)
          rw [← hjn]
          exact ih j hj
    have hfin : (s '' Set.Iio N).Finite := (Set.finite_Iio N).image s
    have hev := hs.eventually (hfin.compl_mem_cofinite)
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (hmem n)
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨φ, hφ, ?_⟩
  intro m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hP n (φ m) (hφ h) hmn
  · exact hP m (φ n) (hφ h) hmn.symm

open Filter Topology in
theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1.H1 := by
  intro X t hX h3 h4 h5 ⟨x, hx⟩
  -- an infinite compact space has a non-isolated point
  have hna : ∃ a : X, ¬ IsOpen ({a} : Set X) := by
    by_contra! h
    have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr h
    exact hX (Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete)
  obtain ⟨a, ha⟩ := hna
  obtain ⟨f, hf⟩ := h5.exists_equiv x a
  have : (nhds a).IsCountablyGenerated := by
    rw [← hf, ← f.map_nhds_eq]
    infer_instance
  have : (𝓝[≠] a).NeBot := by
    rw [isOpen_singleton_iff_punctured_nhds] at ha
    exact ⟨ha⟩
  obtain ⟨s, hs⟩ := exists_seq_tendsto (𝓝[≠] a)
  obtain ⟨φ, hφ, hinj⟩ := OMA.R1FCHom.exists_injective_subseq s (hs.mono_right (nhdsNE_le_cofinite a))
  exact ⟨s ∘ φ, hinj, a, (hs.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop⟩
