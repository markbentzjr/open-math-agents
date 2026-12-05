import OMAStatements.S_oeis_a244884

open PowerSeries

noncomputable def Z1 (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * d⁄dX ℚ f
lemma Z2 (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (Z1 f) = coeff n f * (n : ℚ) := by
  cases n with
  | zero => simp [Z1, coeff_zero_X_mul]
  | succ n => simp [Z1, coeff_derivative, Nat.cast_succ]
lemma Z3 (n k : ℕ) (h : k ≤ n) (f : ℚ⟦X⟧) :
    coeff n (X ^ k * f) = coeff (n - k) f := by
  conv_lhs => rw [← Nat.sub_add_cancel h]
  exact coeff_X_pow_mul f k (n - k)

theorem OMA.solution : type_of% @OMA.S_oeis_a244884.main := by
  intro S G hS _ hG n hn
  have twoNeZero : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff (R := ℚ)) h
    norm_num [map_ofNat] at hc
  have dTwo : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := (d⁄dX ℚ).map_natCast 2
  have dThree : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := (d⁄dX ℚ).map_natCast 3

  have hSd : S * d⁄dX ℚ S = -1 - 3 * X := by
    have hd := congrArg (fun f : ℚ⟦X⟧ => d⁄dX ℚ f) hS
    change d⁄dX ℚ (S ^ 2) = d⁄dX ℚ (1 - 2 * X - 3 * X ^ 2) at hd
    simp only [derivative_pow, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, derivative_X, dTwo, dThree] at hd
    push_cast at hd
    apply mul_left_cancel₀ twoNeZero
    linear_combination hd
  have hQS : (1 - 2 * X - 3 * X ^ 2) * d⁄dX ℚ S = (-1 - 3 * X) * S := by
    linear_combination S * hSd - d⁄dX ℚ S * hS
  have hH : 2 * X ^ 2 * G = 1 - 2 * X + X ^ 2 + 2 * X ^ 3 - (1 - X) * S := by
    apply mul_left_cancel₀ twoNeZero
    linear_combination (-1 + X + S) * hG + (G - X) * hS
  have hHd : 4 * X * G + 2 * X ^ 2 * d⁄dX ℚ G =
      -2 + 2 * X + 6 * X ^ 2 + S - (1 - X) * d⁄dX ℚ S := by
    have hd := congrArg (fun f : ℚ⟦X⟧ => d⁄dX ℚ f) hH
    change d⁄dX ℚ (2 * X ^ 2 * G) =
      d⁄dX ℚ (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - (1 - X) * S) at hd
    simp only [derivative_pow, map_add, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, derivative_X, dTwo] at hd
    push_cast at hd
    linear_combination hd

  have ode : (1 - 3 * X - X ^ 2 + 3 * X ^ 3) * (X * d⁄dX ℚ G) +
      (2 - 4 * X - 2 * X ^ 2) * G = 2 - X - 5 * X ^ 2 - 3 * X ^ 3 + 3 * X ^ 4 := by
    apply mul_left_cancel₀ (mul_ne_zero twoNeZero (X_ne_zero (R := ℚ)))
    linear_combination (1 - X) * (1 - 2 * X - 3 * X ^ 2) * hHd +
      2 * (1 - 3 * X ^ 2) * hH - (1 - X) ^ 2 * hQS

  have odeG :
      Z1 G + 2 * G + X ^ 1 * (-3 * Z1 G - 4 * G) + X ^ 2 * (-1 * Z1 G - 2 * G) +
        X ^ 3 * (3 * Z1 G) =
      2 - X - 5 * X ^ 2 - 3 * X ^ 3 + 3 * X ^ 4 := by
    simp only [Z1]
    linear_combination ode

  have hc := congrArg (coeff n) odeG
  simp only [map_add, map_sub, Z3 n 1 (by omega), Z3 n 2 (by omega), Z3 n 3 (by omega), map_neg, neg_mul,
    one_mul, ← map_ofNat C, coeff_C_mul, coeff_C, Z2, coeff_X, coeff_X_pow, if_neg (by omega : n ≠ 0),
    if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2), if_neg (by omega : n ≠ 3),
    if_neg (by omega : n ≠ 4), mul_zero, add_zero, sub_zero] at hc
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)] at hc
  push_cast at hc
  linear_combination hc
