import OMAStatements.S_mo_134410

open OMA.S_mo_134410

private theorem rotationBlock (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : b < t) :
    ∃ R : Two, R * R.transpose = 1 ∧ (∀ i, |R i i| < 1) ∧
      Polynomial.X ∣ ((diagTwo a b) ^ 2 +
        t • (R * diagTwo a b + diagTwo a b * R.transpose)).charpoly := by
  let r := (t * (a - b) - a * b) / (t * (a + b))
  have hp : 0 < t * (a + b) := mul_pos (lt_trans hb ht) (add_pos ha hb)
  have hlo : -1 < r := by
    apply (lt_div_iff₀ hp).2
    nlinarith only [mul_pos ha (show 0 < 2*t-b by linarith)]
  have hhi : r < 1 := by
    apply (div_lt_iff₀ hp).2
    nlinarith only [mul_pos hb (show 0 < 2*t+a by linarith)]
  let s := Real.sqrt (1-r^2)
  have hs : s^2 = 1-r^2 := Real.sq_sqrt (by
    nlinarith only [mul_pos (sub_pos.mpr hhi) (show 0 < 1+r by linarith)])
  have hr : a*b + t*(a+b)*r = t*(a-b) := by
    dsimp [r]
    field_simp [(lt_trans hb ht).ne', (add_pos ha hb).ne']
    ring
  let R : Two := !![r, -s; s, r]
  refine ⟨R, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith only [hs]
  · intro i
    fin_cases i <;> simpa [R] using abs_lt.mpr ⟨hlo, hhi⟩
  · let H := (diagTwo a b)^2 + t • (R * diagTwo a b + diagTwo a b * R.transpose)
    change Polynomial.X ∣ H.charpoly
    have hdet : H.det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [H, pow_two, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
      norm_num [R, diagTwo]
      calc
        _ = (a*b + t*(a+b)*r)^2 - (t*(a-b))^2 := by
          linear_combination -(t*(a-b))^2 * hs
        _ = 0 := by rw [hr]; ring
    rw [Matrix.charpoly_fin_two, hdet, map_zero, add_zero]
    exact ⟨Polynomial.X - Polynomial.C H.trace, by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_134410.main := by
  intro a b c d ha hb hc hd t ht
  obtain ⟨R, hR, hdiagR, hdivR⟩ := rotationBlock a b t ha hb (by linarith)
  obtain ⟨S, hS, hdiagS, hdivS⟩ := rotationBlock c d t hc hd (by linarith)
  refine ⟨joinBlocks R S, ?_, ?_, ?_⟩
  · simp [joinBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hR, hS]
  · intro i
    cases i with
    | inl j => exact hdiagR j
    | inr j => exact hdiagS j
  · simpa only [joinBlocks, pow_two, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.fromBlocks_smul, Matrix.transpose_zero, mul_zero, zero_mul,
      add_zero, zero_add, smul_zero, Matrix.charpoly_fromBlocks_zero₁₂] using
      (mul_dvd_mul hdivR hdivS)
