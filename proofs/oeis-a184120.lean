import OMAStatements.S_oeis_a184120

open PowerSeries

private theorem derivative_numeral (m : ℕ) [m.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat m : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C m]
  exact derivative_C

private theorem coeff_X_derivative (G : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * derivative ℚ G) = (k : ℚ) * coeff k G := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, mul_comm]
    simp only [Nat.cast_add, Nat.cast_one]

private theorem two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : ℚ⟦X⟧ => constantCoeff f) h
  simp only [map_ofNat, map_zero] at hc
  norm_num at hc

private theorem generating_function_ode (T G : ℚ⟦X⟧)
    (hT : T ^ 2 * (1 + 4 * X + 2 * X ^ 2) = 1 + 2 * X ^ 2)
    (hG : 2 * X * G = 1 - T) :
    (X * derivative ℚ G)
      + C 4 * (X ^ 1 * (X * derivative ℚ G))
      + C 4 * (X ^ 2 * (X * derivative ℚ G))
      + C 8 * (X ^ 3 * (X * derivative ℚ G))
      + C 4 * (X ^ 4 * (X * derivative ℚ G))
      + G
      + C 6 * (X ^ 1 * G)
      + C 4 * (X ^ 2 * G)
      + C 4 * (X ^ 3 * G)
      + C 4 * (X ^ 4 * G) =
      1 - C 2 * X ^ 2 := by
  have hd : 2 * T * derivative ℚ T * (1 + 4 * X + 2 * X ^ 2) + T ^ 2 * (4 + 4 * X) =
      4 * X := by
    have h := congrArg (fun f : ℚ⟦X⟧ => derivative ℚ f) hT
    simp [derivative_numeral, Derivation.leibniz, smul_eq_mul, pow_two] at h
    linear_combination h
  have hRadicalODE : (1 + 2 * X ^ 2) * (1 + 4 * X + 2 * X ^ 2) * derivative ℚ T = -2 * (1 - 2 * X ^ 2) * T := by
    apply mul_left_cancel₀ two_ne
    linear_combination (T * (1 + 4 * X + 2 * X ^ 2)) * hd -
      (2 * (1 + 4 * X + 2 * X ^ 2) * derivative ℚ T + T * (4 + 4 * X)) * hT
  have hTG : T = 1 - 2 * X * G := by
    linear_combination hG
  have hTd : derivative ℚ T = -(2 * G + 2 * X * derivative ℚ G) := by
    have h := congrArg (fun f : ℚ⟦X⟧ => derivative ℚ f) hTG
    simp [derivative_numeral, Derivation.leibniz, smul_eq_mul] at h
    linear_combination h
  rw [map_ofNat C 2, map_ofNat C 4, map_ofNat C 6, map_ofNat C 8]
  apply mul_left_cancel₀ two_ne
  linear_combination -hRadicalODE + (1 + 2 * X ^ 2) * (1 + 4 * X + 2 * X ^ 2) * hTd + 2 * (1 - 2 * X ^ 2) * hTG

theorem OMA.solution : type_of% @OMA.S_oeis_a184120.main := by
  intro T G hT _ hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hc := congrArg (coeff (k + 4)) (generating_function_ode T G hT hG)
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_derivative] at hc
  simp [coeff_X_pow, coeff_one] at hc ⊢
  linear_combination hc
