import OMAStatements.S_mo_291208

-- Counterexample (an obtuse triangle, as in the answer's correction): the sites
-- `(3,4)`, `(-3,4)`, `(0,5)` lie on the circle of radius `5` about the origin,
-- so the origin is a Voronoi vertex, but every point of their convex hull has
-- second coordinate at least `4`.

open OMA.S_mo_291208 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291208.main) := by
  intro h
  have hv : IsVoronoiVertex {((3 : ℝ), (4 : ℝ)), (-3, 4), (0, 5)} (0, 0) := by
    refine ⟨(3, 4), by simp, (-3, 4), by simp, (0, 5), by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; have := congrArg Prod.fst e; norm_num at this
    · intro e; have := congrArg Prod.fst e; norm_num at this
    · intro e; have := congrArg Prod.fst e; norm_num at this
    · simp only [sqd]; norm_num
    · simp only [sqd]; norm_num
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> simp only [sqd] <;> norm_num
  have hmem := h _ _ hv
  have hsub : convexHull ℝ (({((3 : ℝ), (4 : ℝ)), (-3, 4), (0, 5)} : Finset (ℝ × ℝ)) :
      Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | 4 ≤ p.2} := by
    apply convexHull_min
    · intro q hq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> simp <;> norm_num
    · exact (convex_Ici (4 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have := hsub hmem
  simp at this
  norm_num at this
