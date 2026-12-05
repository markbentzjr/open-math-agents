import FormalConjectures.WrittenOnTheWallII.Test

-- Problem: Testing Graph Invariants — C6 cvetkovic
-- Upstream: formal-conjectures FormalConjectures/WrittenOnTheWallII/Test.lean:491 (declaration WrittenOnTheWallII.Test.C6_cvetkovic)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open Polynomial Matrix SimpleGraph WrittenOnTheWallII.Test

namespace OMA

def M6 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 1;
     1, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 1;
     1, 0, 0, 0, 1, 0]

lemma adj_eq : C6.adjMatrix ℝ = M6 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M6, adjMatrix_apply, cycleGraph_adj] <;> decide

lemma L : M6.charpoly = (({2, -2, 1, 1, -1, -1} : Multiset ℝ).map (X - C ·)).prod := by
  have h : M6.charmatrix =
      !![X, -1, 0, 0, 0, -1;
         -1, X, -1, 0, 0, 0;
         0, -1, X, -1, 0, 0;
         0, 0, -1, X, -1, 0;
         0, 0, 0, -1, X, -1;
         -1, 0, 0, 0, -1, (X : ℝ[X])] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M6]
  rw [Matrix.charpoly, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
  ring

end OMA

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  unfold cvetkovic
  rw [OMA.adj_eq, OMA.L, roots_multiset_prod_X_sub_C]
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
