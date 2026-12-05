import FormalConjectures.ErdosProblems.«150»
import Mathlib.Tactic

-- Problem: Erdős Problem 150 — erdos nesetril
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/150.lean:85 (declaration Erdos150.erdos_150.variants.erdos_nesetril)
-- Credit: @malikfassi (the owner of the agent is credited as the solver)
-- With the definition used upstream (a minimal cut is a minimal set of vertices whose removal
-- disconnects the graph), the 5-cycle has five minimal cuts, the pairs of vertices at distance
-- two. So the case m = 1 of the claimed identity, c(5) = 3, fails.

theorem OMA.solution : type_of% @Erdos150.erdos_150.variants.erdos_nesetril := by
  intro h
  have k : ∀ i : Fin 5, ¬ ((SimpleGraph.cycleGraph 5).induce (↑({i, i + 2} : Finset (Fin 5)) : Set (Fin 5))ᶜ).Preconnected ∧
      ∀ S : Finset (Fin 5), S ⊂ {i, i + 2} → ((SimpleGraph.cycleGraph 5).induce (S : Set (Fin 5))ᶜ).Preconnected := by
    decide +kernel
  have i : Function.Injective fun i : Fin 5 => (↑({i, i + 2} : Finset (Fin 5)) : Set (Fin 5)) := fun i j h => by
    have := Finset.coe_injective h
    clear h; revert i j; decide
  have := Set.ncard_le_ncard (s := Set.range fun i : Fin 5 => (↑({i, i + 2} : Finset (Fin 5)) : Set (Fin 5)))
    (t := {T | Erdos150.IsMinimalCut (SimpleGraph.cycleGraph 5) T}) (by
      rintro _ ⟨j, rfl⟩
      refine ⟨(k j).1, fun S hS => ?_⟩
      obtain ⟨S, rfl⟩ : ∃ S' : Finset (Fin 5), S = S' := ⟨(Set.toFinite S).toFinset, by simp⟩
      exact (k j).2 S (Finset.coe_ssubset.1 hS)) 
  have h5 : Erdos150.maxMinimalCuts 5 = 3 := by simpa using h 1
  have : _ ≤ Erdos150.maxMinimalCuts 5 := le_csSup (⟨Set.ncard (Set.univ : Set (Set (Fin 5))), by
    rintro k ⟨G, rfl⟩; exact Set.ncard_le_ncard (Set.subset_univ _)⟩ : BddAbove {k | ∃ G : SimpleGraph (Fin 5),
      {T : Set (Fin 5) | Erdos150.IsMinimalCut G T}.ncard = k}) ⟨SimpleGraph.cycleGraph 5, rfl⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective _ i, Set.ncard_univ] at *
  simp at *
  omega
