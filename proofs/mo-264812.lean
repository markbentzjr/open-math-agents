import OMAStatements.S_mo_264812

namespace OMA.P_mo_264812

theorem solution_main :
    (∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (E : Type) [AddCommGroup E]
      [Module 𝕜 E] [TopologicalSpace E], T2Space E → IsTopologicalAddGroup E →
      ContinuousSMul 𝕜 E → LocallyCompactSpace E → FiniteDimensional 𝕜 E) ∧
    (∃ (E : Type) (_ : AddCommGroup E) (_ : Module (ZMod 2) E) (_ : TopologicalSpace E),
      T2Space E ∧ IsTopologicalAddGroup E ∧ ContinuousSMul (ZMod 2) E ∧
        LocallyCompactSpace E ∧ ¬ FiniteDimensional (ZMod 2) E) := by
  refine ⟨?_, ?_⟩
  · intro 𝕜 _ _ E _ _ _ h2 h3 h4 h5
    exact FiniteDimensional.of_locallyCompactSpace 𝕜
  · have hd : DiscreteTopology (ZMod 2) := inferInstance
    have : IsTopologicalAddGroup (ZMod 2) := inferInstance
    have : ContinuousSMul (ZMod 2) (ZMod 2) := inferInstance
    refine ⟨ℕ → ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_⟩
    intro hfin
    have : Finite (ℕ → ZMod 2) := Module.finite_of_finite (ZMod 2)
    exact (not_finite (ℕ → ZMod 2))

end OMA.P_mo_264812

theorem OMA.solution : type_of% @OMA.S_mo_264812.main := OMA.P_mo_264812.solution_main
