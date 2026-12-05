import OMAStatements.S_mo_182413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182413.main := by
  intro n
  refine ⟨(MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1) ^ n, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h : (MvPolynomial.C (2 : ℤ) * MvPolynomial.X (0 : Fin 2) *
        MvPolynomial.X 1).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℤ)) (MvPolynomial.X (0 : Fin 2))
      simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] at h1 ⊢
      omega
    calc n * _ ≤ n * 2 := Nat.mul_le_mul_left _ h
      _ = 2 * n := mul_comm _ _
  · have hv : MvPolynomial.aeval ![Real.cos (Real.pi / 8), Real.sin (Real.pi / 8)]
        (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
        2 * Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) := by
      simp
    have h2 : 2 * Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.sqrt 2 / 2 := by
      have h := Real.sin_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
      linarith
    have h3 : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
      rw [show (2 : ℝ) ^ n = (Real.sqrt 2 ^ n) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
      exact Real.sqrt_sq (by positivity)
    have hs : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      rw [div_eq_div_iff (by norm_num) (by positivity)]
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [map_pow, hv, h2, h3, hs, one_div, inv_pow, one_div]
