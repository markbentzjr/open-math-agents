import OMAStatements.S_mo_75850

-- Problem: mo-75850
-- Credit: @Aryan-Poonacha

open Filter Topology

theorem unitInterval_bounded : Bornology.IsBounded (Set.univ : Set unitInterval) := by
  rw [Metric.isBounded_iff]
  refine ⟨1, fun x _ y _ => ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75850.main) := by
  intro h
  have hfu := h ℕ unitInterval unitInterval_bounded
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht
  set f0 : C(ℕ, unitInterval) := ContinuousMap.const ℕ 0
  set S : Set C(ℕ, unitInterval) := {g | ∀ x, dist (f0 x) (g x) < t x} with hS
  have hSo : IsOpen[OMA.S_mo_75850.fineTopology ℕ unitInterval] S :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨f0, t, continuous_of_discreteTopology, fun n => by positivity, rfl⟩
  rw [hfu, OMA.S_mo_75850.uniformTopology, isOpen_induced_iff] at hSo
  obtain ⟨V, hVo, hVS⟩ := hSo
  have hf0 : f0 ∈ S := fun n => by simp [f0, t]; positivity
  have hmem : UniformFun.ofFun (⇑f0) ∈ V := by
    rw [← hVS] at hf0; exact hf0
  obtain ⟨ε, hε, hball⟩ := ((UniformFun.hasBasis_nhds_of_basis ℕ unitInterval _
    Metric.uniformity_basis_dist).mem_iff.1 (hVo.mem_nhds hmem))
  set c : ℝ := min (ε / 2) 1 with hc
  have hc0 : 0 < c := lt_min (by positivity) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  set g : C(ℕ, unitInterval) := ContinuousMap.const ℕ ⟨c, hc0.le, hc1⟩
  have hgV : UniformFun.ofFun (⇑g) ∈ V := by
    apply hball
    intro n
    simp only [Set.mem_ofPred_eq, UniformFun.toFun_ofFun, f0, g, ContinuousMap.const_apply]
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [Set.Icc.coe_zero, zero_sub, abs_neg]
    rw [abs_of_pos hc0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgS : g ∈ S := by rw [← hVS]; exact hgV
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc0
  have := hgS n
  simp only [f0, g, ContinuousMap.const_apply, Subtype.dist_eq, Real.dist_eq,
    Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_pos hc0, t] at this
  linarith
