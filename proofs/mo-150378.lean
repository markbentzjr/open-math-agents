import OMAStatements.S_mo_150378

open MeasureTheory Set Polynomial OMA.S_mo_150378

theorem OMA.solution : type_of% @OMA.S_mo_150378.main := by
  intro α δ k n _ hδ
  let P := laguerre α k ^ 3 * laguerre α n
  let R := Finset.range (P.natDegree + 1)
  let term (j : ℕ) (x : ℝ) := P.coeff j * (Real.exp (-x) * x ^ (α - δ + j))
  have hpos (j : ℕ) : 0 < α - δ + (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hint (j : ℕ) : IntegrableOn (term j) (Ioi 0) := by
    simpa [term, IntegrableOn] using (Real.GammaIntegral_convergent (hpos j)).const_mul (P.coeff j)
  calc
    _ = ∫ x : ℝ in Ioi 0, ∑ j ∈ R, term j x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change (laguerre α k).eval x ^ 3 * (laguerre α n).eval x * x ^ (α - δ) * Real.exp (-x) = _
      rw [← Polynomial.eval_pow, ← Polynomial.eval_mul, Polynomial.eval_eq_sum_range,
        Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [term, P]
      rw [Real.rpow_add (show 0 < x from hx), Real.rpow_natCast]
      ring
    _ = ∑ j ∈ R, ∫ x : ℝ in Ioi 0, term j x := integral_finsetSum R (fun j _ => hint j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [term]
      rw [integral_const_mul, Real.Gamma_eq_integral (hpos j)]
      simp [P]
