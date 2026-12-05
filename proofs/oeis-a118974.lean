import OMAStatements.S_oeis_a118974
import Mathlib

/-!
Proof. S ^ 2 = R, and the generating function G satisfies D G = A + B S with polynomials A, B, D.
Differentiating both identities and eliminating S and its derivative gives one first order linear
equation T : p1 G' + p0 G = q with polynomial coefficients, namely the combination
2 R B (D G)' - (2 R B' + B R') (D G - A - B S) + B^2 S (S^2)' - 2 B^2 S' (S^2 - R).
The stated recurrence is the coefficient of X^(m + K) in a polynomial multiple of T (and of the
derivatives of T when the coefficients of the recurrence have degree above one in n); where the
multiplier is a rational function, its denominator is cancelled first.
-/

open OMA.S_oeis_a118974 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a118974.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) * S) * (8 - 6 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧)⁻¹) = G
  have hG : (8 - 6 * X ^ 2 - 2 * X ^ 3)*G = 2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have t3 (i : ℕ) : coeff i (X^3 * derivative ℚ (derivative ℚ (derivative ℚ G))) = i * (i - 1) * (i - 2) * coeff i G := by
    rcases i with _ | _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-32*X + 112*X^2 + 56*X^3 + 36*X^4 + 12*X^5 - 92*X^6 - 76*X^7 - 16*X^8)*derivative ℚ G + (32 - 160*X - 40*X^2 - 416*X^3 - 332*X^4 + 112*X^5 + 132*X^6 + 24*X^7)*G = -192*X^4 + 64*X^5 + 208*X^6 + 96*X^7 + 32*X^8 + 8*X^9 := by
    linear_combination (-4*X + 14*X^2 + 4*X^3 + 14*X^4 + 8*X^5)*h2 - (-4 + 20*X + 8*X^2 + 48*X^3 + 36*X^4)*hG + (4*X^2 + 4*X^3 + 9*X^4 + 8*X^5 + 6*X^6 + 4*X^7 + X^8)*S*h1 - (8*X^2 + 8*X^3 + 18*X^4 + 16*X^5 + 12*X^6 + 8*X^7 + 2*X^8)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have T2 := congrArg (derivative ℚ) T1
  simp [e, Derivation.leibniz] at T2
  simp only [map_ofNat] at T2
  have key : 136*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G))) - 612*(X*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) + 204*(X^2*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) + 272*(X^3*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 792*(X^2*derivative ℚ (derivative ℚ G)) + 2544*(X*(X^2*derivative ℚ (derivative ℚ G))) - 372*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 456*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 2064*(X*derivative ℚ G) - 6000*(X*(X*derivative ℚ G)) + 672*(X^2*(X*derivative ℚ G)) - 192*(X^3*(X*derivative ℚ G)) - 2064*G + 6720*(X*G) - 720*(X^2*G) + 48*(X^3*G) = -96*X^4 - 576*X^5 := by
    refine mul_left_cancel₀ (a := 16 + 32*X + 56*X^2 + 72*X^3 + 65*X^4 + 48*X^5 + 26*X^6 + 8*X^7 + X^8) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-1032 - 1544*X - 2272*X^2 - 2244*X^3 - 810*X^4)*T + (464*X + 600*X^2 + 784*X^3 + 736*X^4 + 218*X^5)*T1 + (-68*X^2 - 68*X^3 - 85*X^4 - 68*X^5 - 17*X^6)*T2
  have h := congrArg (coeff (m+6)) key
  simp [e, coeff_C_mul, t, t2, t3, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
