import FormalConjectures.ErdosProblems.«739»

-- Problem: Erdős Problem 739 — aleph zero
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/739.lean:75 (declaration Erdos739.erdos_739.variants.aleph_zero)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Cardinal SimpleGraph



theorem OMA.solution : type_of% @Erdos739.erdos_739.variants.aleph_zero := by
  intro V G hG
  have L : ∀ {W : Type _} {H : SimpleGraph W} {α : Type}, H.Coloring α → H.chromaticCardinal ≤ lift #α :=
    fun c => csInf_le' ⟨ULift _, by simp, ⟨.mk (fun v => ⟨c v⟩) fun h e => c.valid h (ULift.up.inj e)⟩⟩
  have hfin : ∀ n : ℕ, ∃ G' : G.Subgraph, G'.verts.Finite ∧ ¬ G'.coe.Colorable n := fun n => by
    by_contra hcon
    push Not at hcon
    obtain ⟨c⟩ : G.Colorable n := nonempty_hom_of_forall_finite_subgraph_hom fun G' h => (hcon G' h).some
    exact natCast_lt_aleph0.not_gt (by simpa using hG.trans_le (L c))
  choose S hSfin hScol using hfin
  refine ⟨⨆ n, S n, le_antisymm ?_ ?_⟩
  · have : Countable (⨆ n, S n).verts := (Subgraph.verts_iSup ▸ Set.countable_iUnion fun n => (hSfin n).countable : Set.Countable _).to_subtype
    obtain ⟨f, hf⟩ := exists_injective_nat (⨆ n, S n).verts
    simpa using L (.mk f fun h e => h.ne (hf e))
  · by_contra hlt
    push Not at hlt
    obtain ⟨C, hC, ⟨c⟩⟩ := csInf_mem (α := Cardinal) (s := {κ | ∃ (C : Type _) (_ : #C = κ), Nonempty ((⨆ n, S n).coe.Coloring C)}) ⟨_, _, rfl, ⟨.mk id fun h => h.ne⟩⟩
    have : Finite C := lt_aleph0_iff_finite.1 (hC.trans_lt hlt)
    have := Fintype.ofFinite C
    exact hScol _ (c.colorable.of_hom (Subgraph.inclusion (le_iSup S (Fintype.card C))))
