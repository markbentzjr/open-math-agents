import OMAStatements.S_oeis_a177184
open OMA.S_oeis_a177184 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a177184.main := by
  have T : (1 - X : ℤ⟦X⟧)^2 * mk (fun n => -(n:ℤ) - 3) = C 2 * X - C 3 := by
    ext (_|_|n) <;> simp [sq, sub_mul, mul_sub, mul_assoc, -eq_intCast]
  have Q : mk a = 1 + C 8 * X + X * mk a ^ 2 + X^2 * mk (fun n => -(n:ℤ) - 3) := by
    ext (_|_|n)
    iterate 2 simp [a, coeff_X_pow_mul', -eq_intCast]
    · rw [coeff_mk, a, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => a j * a (n+1-j))]
      simp [coeff_X_pow_mul', -eq_intCast]
      rw [sq, coeff_mul]
      simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      ring
  have S : (1 - X - C 2 * X * (1 - X) * mk a)^2 = 1 - C 6 * X - C 23 * X^2 + C 72 * X^3 - C 40 * X^4 := by
    simp only [map_ofNat] at *
    linear_combination (-4*X*(1-X)^2) * Q - 4*X^3 * T
  have D := congrArg (d⁄dX ℤ) S
  simp [-eq_intCast] at D
  have E : C 4 * ((X - C 7*X^2 - C 17*X^3 + C 95*X^4 - C 112*X^5 + C 40*X^6) * d⁄dX ℤ (mk a)
      + (1 - C 5*X + C 9*X^2 - C 13*X^3 + C 4*X^4) * mk a
      - (1 + C 13*X - C 54*X^2 + C 58*X^3 - C 20*X^4)) = 0 := by
    simp only [map_ofNat] at *
    linear_combination 2 * (-1 - 2*(1-2*X)*mk a - 2*X*(1-X)*d⁄dX ℤ (mk a)) * S - (1 - X - 2 * X * (1 - X) * mk a) * D
  intro n hn
  obtain rfl | h := hn.eq_or_lt
  · decide +kernel
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have := congrArg (coeff (m+6)) E
  simp [mul_add, add_mul, sub_mul, mul_sub, mul_assoc, coeff_X_pow_mul', coeff_derivative, add_assoc, -eq_intCast] at this
  push_cast at *
  linarith
