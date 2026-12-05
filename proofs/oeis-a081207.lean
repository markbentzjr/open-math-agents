import OMAStatements.S_oeis_a081207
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

open OMA.S_oeis_a081207 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a081207.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (((1 + X) * S) * (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)⁻¹) = G
  have hG : (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4)*G = (1 + X) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (2 - 6*X - 4*X^2 + 4*X^3 + 22*X^4 + 22*X^5 + 4*X^6 - 4*X^7 - 6*X^8 + 2*X^9)*derivative ℚ G + (-4 + 8*X - 2*X^2 + 22*X^3 + 6*X^5 - 12*X^6 - 2*X^7 + 2*X^8)*G = 0 := by
    linear_combination (2 - 2*X - 6*X^2 - 6*X^3 - 2*X^4 + 2*X^5)*h2 - (-8*X - 10*X^2 - 6*X^3 + 6*X^4)*hG + (1 + 2*X + X^2)*S*h1 - (2 + 4*X + 2*X^2)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 2*(X^2*derivative ℚ (derivative ℚ G)) - 4*(X*(X^2*derivative ℚ (derivative ℚ G))) - 2*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 4*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 2*(X^4*(X^2*derivative ℚ (derivative ℚ G))) - 2*(X*derivative ℚ G) - 2*(X*(X*derivative ℚ G)) - 4*(X^2*(X*derivative ℚ G)) - 14*(X^3*(X*derivative ℚ G)) + 10*(X^4*(X*derivative ℚ G)) + 4*(X*G) - 4*(X^2*G) - 2*(X^3*G) + 6*(X^4*G) = 0 := by
    refine mul_left_cancel₀ (a := 1 - 3*X - 2*X^2 + 2*X^3 + 11*X^4 + 11*X^5 + 2*X^6 - 2*X^7 - 3*X^8 + X^9) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-X + 4*X^2 + 3*X^3 + 8*X^4 - 5*X^5)*T + (X^2 - 2*X^3 - X^4 - 2*X^5 + X^6)*T1
  have h := congrArg (coeff (m+4)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(2)
