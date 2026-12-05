import OMAStatements.S_mo_182144
import Mathlib

-- Problem: MathOverflow 182144: for T ⊆ [0,1] closed in the lower limit topology, T minus its
-- right condensation points is countable.
-- Upstream: formal-conjectures statements/mo-182144.lean:0 (declaration OMA.S_mo_182144.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! A non-condensation point `t` has `[t, q) ∩ T` countable for some rational `q > t`, so it lies
in `A_q = {t ∈ T | t < q, [t, q) ∩ T countable}`. Each `A_q` is countable: with `u_n ∈ A_q`
decreasing to `inf A_q`, `A_q ⊆ {inf A_q} ∪ ⋃_n [u_n, q) ∩ T`. (Closedness is not needed.) -/

namespace OMA.MO182144

open Filter Topology

theorem countable_of_right (X : Set ℝ) (hb : BddBelow X)
    (h : ∀ t ∈ X, (Set.Ici t ∩ X).Countable) : X.Countable := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · rw [hX]; exact Set.countable_empty
  obtain ⟨u, -, hu, huX⟩ := exists_seq_tendsto_sInf hX hb
  have hsub : X ⊆ {sInf X} ∪ ⋃ n, (Set.Ici (u n) ∩ X) := by
    intro t ht
    by_cases heq : t = sInf X
    · exact Or.inl heq
    · have hlt : sInf X < t := lt_of_le_of_ne (csInf_le hb ht) (Ne.symm heq)
      obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds hlt)).exists
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, le_of_lt hn, ht⟩)
  exact ((Set.countable_singleton _).union
    (Set.countable_iUnion fun n => h (u n) (huX n))).mono hsub

theorem solve : ∀ T : Set ℝ, T ⊆ Set.Icc 0 1 →
    (∀ (u : ℕ → ℝ) (t : ℝ), (∀ n, u n ∈ T) → (∀ n, t ≤ u n) →
      Filter.Tendsto u Filter.atTop (nhds t) → t ∈ T) →
    (T \ {t | ∀ ε : ℝ, 0 < ε → ¬ (Set.Ico t (t + ε) ∩ T).Countable}).Countable := by
  intro T hT _
  let A : ℚ → Set ℝ := fun q => {t | t ∈ T ∧ t < q ∧ (Set.Ico t (q : ℝ) ∩ T).Countable}
  have hA : ∀ q, (A q).Countable := by
    intro q
    apply countable_of_right
    · exact ⟨0, fun t ht => (hT ht.1).1⟩
    · intro t ht
      apply ht.2.2.mono
      rintro s ⟨hs1, hs2⟩
      exact ⟨⟨hs1, hs2.2.1⟩, hs2.1⟩
  apply (Set.countable_iUnion hA).mono
  rintro t ⟨htT, htc⟩
  simp only [Set.mem_setOf_eq, not_forall, not_not] at htc
  obtain ⟨ε, hε, hc⟩ := htc
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  refine Set.mem_iUnion.mpr ⟨q, htT, hq1, hc.mono ?_⟩
  rintro s ⟨⟨hs1, hs2⟩, hsT⟩
  exact ⟨⟨hs1, by linarith⟩, hsT⟩

end OMA.MO182144

theorem OMA.solution : type_of% @OMA.S_mo_182144.main := OMA.MO182144.solve
