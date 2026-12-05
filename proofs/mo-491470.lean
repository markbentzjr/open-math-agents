import OMAStatements.S_mo_491470

open MeasureTheory Set Filter OMA.S_mo_491470
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_491470.main := by
  intro γ s A a _ hA _ _ hSample hApprox y
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, c, hc, hJ⟩ := hApprox y (ε / 2) (by positivity)
  let g (m : ℕ) := ∑ i ∈ J, c i * eventProbability (γ (s i)) (A m)
  have hsum : Tendsto g atTop (𝓝 (∑ i ∈ J, c i * a)) :=
    tendsto_finsetSum J (fun i _ => (hSample i).const_mul (c i))
  rw [← Finset.sum_mul, hc, one_mul] at hsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum (ε / 2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have hclose : dist (eventProbability (γ y) (A m)) (g m) ≤ ε / 2 := by
    simpa only [Real.dist_eq, g] using hJ (A m) (hA m)
  calc
    dist (eventProbability (γ y) (A m)) a ≤
        dist (eventProbability (γ y) (A m)) (g m) + dist (g m) a := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hclose (hN m hm)
    _ = ε := by ring
