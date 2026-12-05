import OMAStatements.S_oeis_a126322

open PowerSeries

namespace OMA.Proof_oeis_a126322

open OMA.S_oeis_a126322

private lemma hasSubst_R_sub_one : HasSubst (R - 1) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [R]

private lemma S_mul_S : S * S = R := by
  have hsub := hasSubst_R_sub_one
  have h12 : (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
  have h1c : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]
    rfl
  calc
    S * S = ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)) *
        ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)) := rfl
    _ = ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) *
        (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))).subst (R - 1) := by
      rw [← subst_mul hsub]
    _ = (PowerSeries.binomialSeries ℚ ((1 / 2 : ℚ) + (1 / 2 : ℚ))).subst (R - 1) := by
      rw [binomialSeries_add]
    _ = ((1 + X : PowerSeries ℚ) ^ 1).subst (R - 1) := by
      rw [h12, binomialSeries_nat]
    _ = (1 + X : PowerSeries ℚ).subst (R - 1) := by
      rw [pow_one]
    _ = (1 : PowerSeries ℚ).subst (R - 1) + X.subst (R - 1) := by
      rw [subst_add hsub]
    _ = 1 + (R - 1) := by
      rw [h1c, subst_X hsub]
    _ = R := by ring

private lemma two_R_mul_deriv_S :
    2 * R * d⁄dX ℚ S = (-6 + 18 * X - 144 * X ^ 3) * S := by
  have hdR : d⁄dX ℚ R = -6 + 18 * X - 144 * X ^ 3 := by
    have hR : R = 1 - C (6 : ℚ) * X + C (9 : ℚ) * X ^ 2 - C (36 : ℚ) * X ^ 4 := by
      simp only [R, map_ofNat]
    have h6 : d⁄dX ℚ (C (6 : ℚ) * X) = 6 := by
      rw [(d⁄dX ℚ).leibniz, derivative_C, derivative_X]
      simp [smul_eq_mul, map_ofNat]
    have h9 : d⁄dX ℚ (C (9 : ℚ) * X ^ 2) = 18 * X := by
      rw [(d⁄dX ℚ).leibniz, derivative_C, derivative_pow]
      simp [smul_eq_mul, map_ofNat]
      ring
    have h36 : d⁄dX ℚ (C (36 : ℚ) * X ^ 4) = 144 * X ^ 3 := by
      rw [(d⁄dX ℚ).leibniz, derivative_C, derivative_pow]
      simp [smul_eq_mul, map_ofNat]
      ring
    rw [hR, map_sub, map_add, map_sub, derivative_one, h6, h9, h36]
    ring
  have h1 : S • d⁄dX ℚ S + S • d⁄dX ℚ S = -6 + 18 * X - 144 * X ^ 3 := by
    have h0 := congrArg (d⁄dX ℚ) S_mul_S
    rw [(d⁄dX ℚ).leibniz S S, hdR] at h0
    exact h0
  have h2 : S * d⁄dX ℚ S + S * d⁄dX ℚ S = -6 + 18 * X - 144 * X ^ 3 := h1
  calc
    2 * R * d⁄dX ℚ S = 2 * (S * S) * d⁄dX ℚ S := by rw [S_mul_S]
    _ = S * (S * d⁄dX ℚ S + S * d⁄dX ℚ S) := by ring
    _ = S * (-6 + 18 * X - 144 * X ^ 3) := by rw [h2]
    _ = (-6 + 18 * X - 144 * X ^ 3) * S := by ring

private noncomputable def s (m : ℕ) : ℚ := coeff m S

private lemma s_rec (j : ℕ) :
    ((j : ℚ) + 4) * s (j + 4) =
      (6 * ((j : ℚ) + 4) - 9) * s (j + 3) -
        9 * ((j : ℚ) + 1) * s (j + 2) +
        36 * ((j : ℚ) - 2) * s j := by
  have h := congrArg (coeff (j + 3)) two_R_mul_deriv_S
  have hL : coeff (j + 3) (2 * R * d⁄dX ℚ S) =
      2 * ((j : ℚ) + 4) * s (j + 4) -
        12 * ((j : ℚ) + 3) * s (j + 3) +
        18 * ((j : ℚ) + 2) * s (j + 2) -
        72 * (j : ℚ) * s j := by
    have hrew : 2 * R * d⁄dX ℚ S =
        C 2 * d⁄dX ℚ S - C 12 * (X * d⁄dX ℚ S) + C 18 * (X * (X * d⁄dX ℚ S)) -
          C 72 * (X * (X * (X * (X * d⁄dX ℚ S)))) := by
      simp only [R, map_ofNat]
      ring
    rw [hrew, map_sub, map_add, map_sub]
    simp only [coeff_C_mul, coeff_succ_X_mul]
    have hterm4 : coeff j (X * d⁄dX ℚ S) = (j : ℚ) * s j := by
      cases j with
      | zero =>
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
        norm_num
      | succ m =>
        rw [coeff_succ_X_mul, coeff_derivative]
        simp [s]
        ring
    rw [hterm4]
    simp only [coeff_derivative, s]
    push_cast
    ring
  have hR : coeff (j + 3) ((-6 + 18 * X - 144 * X ^ 3) * S) =
      -6 * s (j + 3) + 18 * s (j + 2) - 144 * s j := by
    have hrew : (-6 + 18 * X - 144 * X ^ 3) * S =
        C (-6 : ℚ) * S + C 18 * (X * S) - C 144 * (X * (X * (X * S))) := by
      simp only [map_neg, map_ofNat]
      ring
    rw [hrew, map_sub, map_add]
    simp only [coeff_C_mul, coeff_succ_X_mul, s]
  rw [hL, hR] at h
  linarith

private lemma a_eq (k : ℕ) :
    a k = (-s (k + 4) + 3 * s (k + 3) - 9 * s (k + 2)) / 18 := by
  have h18 : (18 : PowerSeries ℚ)⁻¹ = C (1 / 18 : ℚ) := by
    have h : C (1 / 18 : ℚ) = 1 * (18 : PowerSeries ℚ)⁻¹ := by
      rw [PowerSeries.eq_mul_inv_iff_mul_eq
        (by rw [← map_ofNat (C (R := ℚ)) 18, constantCoeff_C]; norm_num)]
      rw [← map_ofNat (C (R := ℚ)) 18, ← map_mul]
      norm_num
    simpa [one_mul] using h.symm
  have hpoly : coeff (k + 4) (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 : PowerSeries ℚ) = 0 := by
    have hrew : (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 : PowerSeries ℚ) =
        C 1 - C 6 * X + C 18 * X ^ 2 - C 27 * X ^ 3 := by
      simp only [map_one, map_ofNat]
    rw [hrew]
    simp only [map_sub, map_add, coeff_C_mul, coeff_X, coeff_X_pow]
    rw [coeff_C_of_ne_zero (by omega)]
    simp [show k + 4 ≠ 1 by omega, show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega]
  have hser : coeff (k + 4) ((-1 + 3 * X - 9 * X ^ 2) * S) =
      -s (k + 4) + 3 * s (k + 3) - 9 * s (k + 2) := by
    have hrew : (-1 + 3 * X - 9 * X ^ 2) * S =
        C (-1 : ℚ) * S + C 3 * (X * S) - C 9 * (X * (X * S)) := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [hrew, map_sub, map_add]
    simp only [coeff_C_mul, coeff_succ_X_mul, s]
    ring
  rw [a, h18, mul_comm _ (C (1 / 18 : ℚ)), coeff_C_mul, map_add, hpoly, zero_add, hser]
  ring

private theorem solution_main : ∀ n : ℕ, 4 ≤ n →
    (25 * (n : ℚ) ^ 3 + 330 * (n : ℚ) ^ 2 + 2057 * (n : ℚ) + 4548) * a n
      + (-150 * (n : ℚ) ^ 3 - 1755 * (n : ℚ) ^ 2 - 9507 * (n : ℚ) - 12744) * a (n - 1)
      + (225 * (n : ℚ) ^ 3 + 2295 * (n : ℚ) ^ 2 + 8388 * (n : ℚ) - 15876) * a (n - 2)
      + (29484) * a (n - 3)
      + (-900 * (n : ℚ) ^ 3 - 6480 * (n : ℚ) ^ 2 - 9792 * (n : ℚ) + 200448) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega,
    show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega,
    show k + 4 - 4 = k by omega]
  rw [a_eq (k + 4), a_eq (k + 3), a_eq (k + 2), a_eq (k + 1), a_eq k]
  have h4 := s_rec (k + 4)
  have h3 := s_rec (k + 3)
  have h2 := s_rec (k + 2)
  simp only [Nat.add_assoc,
    show (4 + 4 : ℕ) = 8 from rfl, show (4 + 3 : ℕ) = 7 from rfl,
    show (4 + 2 : ℕ) = 6 from rfl, show (3 + 2 : ℕ) = 5 from rfl,
    show (2 + 2 : ℕ) = 4 from rfl, show (1 + 2 : ℕ) = 3 from rfl] at h4 h3 h2 ⊢
  push_cast at h4 h3 h2 ⊢
  linear_combination
    (-25 * ((k : ℚ) + 4) ^ 2 - 230 * ((k : ℚ) + 4) - 1137) / 18 * h4 +
    (75 * ((k : ℚ) + 4) ^ 2 + 765 * ((k : ℚ) + 4) + 3111) / 18 * h3 +
    (-225 * ((k : ℚ) + 4) ^ 2 - 2520 * ((k : ℚ) + 4) - 12528) / 18 * h2

end OMA.Proof_oeis_a126322

theorem OMA.solution : type_of% @OMA.S_oeis_a126322.main :=
  OMA.Proof_oeis_a126322.solution_main
