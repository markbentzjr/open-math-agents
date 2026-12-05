import OMAStatements.S_mo_421810

-- Credit: @connoranderson

open Polynomial Matrix OMA.S_mo_421810
open scoped Polynomial

private noncomputable def D {ι : Type*} (M : Matrix ι ι ℝ[X]) : Matrix ι ι ℝ[X] :=
  M.map Polynomial.derivative

private lemma adj_id {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.charmatrix.adjugate * A.charmatrix.adjugate + A.charpoly • D A.charmatrix.adjugate =
      A.charpoly.derivative • A.charmatrix.adjugate := by
  let P := A.charmatrix; let Q := P.adjugate
  have hd : D (P * Q) = Q + P * D Q := by
    have hmul : D (P * Q) = D P * Q + P * D Q := by
      ext i j; simp [D, Matrix.mul_apply, derivative_mul, Finset.sum_add_distrib]
    have hP : D P = 1 := by ext i j; rcases eq_or_ne i j with rfl | h <;> simp [D, P, *]
    rw [hmul, hP, Matrix.one_mul]
  have hs : D (P * Q) = A.charpoly.derivative • 1 := by
    have hPQ : P * Q = A.charpoly • 1 := P.mul_adjugate
    rw [hPQ]; ext i j; rcases eq_or_ne i j with rfl | h <;> simp [D, *]
  have e := congrArg (Q * ·) (hd.symm.trans hs)
  have hQP : Q * P = A.charpoly • 1 := P.adjugate_mul
  simpa only [Matrix.mul_add, ← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, Q, P] using e

theorem OMA.solution : type_of% @OMA.S_mo_421810.main := by
  classical
  intro n G i z hf hg
  let A := adj G
  have hs : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  have hsp : A.charpoly.derivative.Splits := by
    refine splits_iff_card_roots.mpr ((card_roots' _).antisymm ?_)
    have hc := card_roots_le_derivative A.charpoly
    rw [← hs.splits_charpoly.natDegree_eq_card_roots] at hc
    rw [natDegree_derivative]; omega
  obtain ⟨t, ht⟩ := hsp.mem_range_of_isRoot (derivative_ne_zero.mpr (by simp))
    (by simpa [IsRoot, eval_map, aeval_def] using hf)
  subst ht
  have ev (p : ℝ[X]) : aeval (algebraMap ℝ ℂ t) p = Complex.ofReal (p.eval t) :=
    aeval_algebraMap_apply_eq_algebraMap_eval t p
  have hf' : A.charpoly.derivative.eval t = 0 := Complex.ofReal_eq_zero.mp ((ev _).symm.trans hf)
  have hg' : (A.submatrix i.succAbove i.succAbove).charpoly.derivative.eval t = 0 :=
    Complex.ofReal_eq_zero.mp ((ev _).symm.trans hg)
  rw [ev, Complex.ofReal_eq_zero]
  let P := A.charmatrix; let Q := P.adjugate
  have hsym (j : Fin (n + 1)) : Q j i = Q i j := by
    have hc : P.IsSymm := by
      change A.charmatrix.transpose = A.charmatrix
      rw [← Matrix.charmatrix_transpose, (Matrix.isHermitian_iff_isSymm.mp hs).eq]
    exact hc.adjugate.apply i j
  have hdel : Q i i = (A.submatrix i.succAbove i.succAbove).charpoly := by
    change A.charmatrix.adjugate i i = _
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Even.neg_one_pow ⟨i, rfl⟩, one_mul, Matrix.charpoly]
    congr 1; ext j k
    rcases eq_or_ne j k with rfl | h
    · simp
    · simp [h, i.succAbove_right_injective.ne h, Matrix.submatrix_apply]
  have hd0 : (D Q i i).eval t = 0 := by change (Q i i).derivative.eval t = 0; rwa [hdel]
  have hid := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] => (M i i).eval t) (adj_id A)
  change ((Q * Q) i i + A.charpoly * D Q i i).eval t = (A.charpoly.derivative * Q i i).eval t at hid
  have hss : (∑ j, (Q i j).eval t ^ 2) = 0 := by
    simpa only [Matrix.mul_apply, eval_add, eval_finsetSum, eval_mul, hf', hd0, mul_zero,
      zero_mul, add_zero, hsym, ← sq, eval_pow] using hid
  change P.det.eval t = 0
  rw [Matrix.det_eq_sum_mul_adjugate_row P i, eval_finsetSum]
  refine Finset.sum_eq_zero fun j _ => (eval_mul ..).trans ?_
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ((Q i k).eval t)).mp hss j (Finset.mem_univ j)
  rw [show (Q j i).eval t = 0 from hsym j ▸ sq_eq_zero_iff.mp hj, mul_zero]
