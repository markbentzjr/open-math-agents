import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.house_cvetkovic := by
  classical
  let f : ℝ[X] := X^3 - 2*X^2 - 2*X + 2
  let A := HouseGraph.adjMatrix ℝ
  have hA : A = !![0,1,0,1,0; 1,0,1,0,0; 0,1,0,1,1; 1,0,1,0,1; 0,0,1,1,0] := by
    ext i j
    change (if HouseGraph.Adj i j then (1 : ℝ) else 0) = _
    fin_cases i <;> fin_cases j <;>
      norm_num [HouseGraph, fromEdgeSet_adj, Sym2.eq_iff, Fin.ext_iff]
  have hp : A.charpoly = X * (X+2) * f := by
    rw [hA]
    simp [f, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Matrix.charmatrix_apply, Fin.succAbove]
    ring
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc (by norm_num : (-3/2 : ℝ) ≤ -1)
    f.continuous.continuousOn (show 0 ∈ Set.Icc (f.eval (-3/2)) (f.eval (-1)) by norm_num [f])
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' (by norm_num : (1/2 : ℝ) ≤ 1)
    f.continuous.continuousOn (show 0 ∈ Set.Icc (f.eval 1) (f.eval (1/2)) by norm_num [f])
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
    f.continuous.continuousOn (show 0 ∈ Set.Icc (f.eval 2) (f.eval 3) by norm_num [f])
  have hp' : A.charpoly.roots = (-2) ::ₘ a ::ₘ 0 ::ₘ b ::ₘ c ::ₘ 0 := by
    refine roots_eq_of_natDegree_le_card_of_ne_zero
      (S := ⟨(-2) ::ₘ a ::ₘ 0 ::ₘ b ::ₘ c ::ₘ 0, ?_⟩) ?_ (by change A.charpoly.natDegree ≤ 5; simp) (Matrix.charpoly_monic _).ne_zero
    · simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false, not_or,
        Multiset.nodup_zero, and_true]
      repeat' apply And.intro
      all_goals intro h
      all_goals first | linarith [ha.1, ha.2, hb.1, hb.2, hc.1] | exact h
    · intro x hx
      simp only [Finset.mem_mk, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [hp, hfa, hfb, hfc]
  change Multiset.countP (0 = ·) _ + min (Multiset.countP (0 < ·) _) (Multiset.countP (0 > ·) _) = 3
  rw [hp']
  have h1 : a < 0 := by linarith [ha.2]
  have h2 : 0 < b := by linarith [hb.1]
  have h3 : 0 < c := by linarith [hc.1]
  simp only [Multiset.countP_cons, Multiset.countP_zero]
  norm_num [h1, h1.ne, h1.ne', h1.not_gt, h2, h2.ne, h2.ne', h2.not_gt, h3, h3.ne, h3.ne', h3.not_gt]
