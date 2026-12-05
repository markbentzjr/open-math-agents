import OMAStatements.S_oeis_a073155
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

open OMA.S_oeis_a073155 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a073155.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X - 8 * X ^ 2 - 4 * X ^ 3 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((X + 2 * X ^ 2 + X ^ 3 + (-X - 2 * X ^ 2 - X ^ 3) * S) * (2 + 8 * X + 12 * X ^ 2 + 8 * X ^ 3 + 2 * X ^ 4 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 + 8 * X + 12 * X ^ 2 + 8 * X ^ 3 + 2 * X ^ 4)*G = X + 2 * X ^ 2 + X ^ 3 + (-X - 2 * X ^ 2 - X ^ 3) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : 4*(X*derivative ℚ G) - 12*(X*(X*derivative ℚ G)) - 48*(X^2*(X*derivative ℚ G)) - 48*(X^3*(X*derivative ℚ G)) - 16*(X^4*(X*derivative ℚ G)) - 4*G + 28*(X*G) + 56*(X^2*G) + 40*(X^3*G) + 8*(X^4*G) = 4*X^2 + 12*X^3 := by
    refine mul_left_cancel₀ (a := 1 + 5*X + 10*X^2 + 10*X^3 + 5*X^4 + X^5) (fun z => by simpa using congrArg constantCoeff z) ?_
    linear_combination (-1)*((-2*X + 4*X^2 + 30*X^3 + 48*X^4 + 32*X^5 + 8*X^6)*h2 - (-2 + 4*X + 66*X^2 + 144*X^3 + 120*X^4 + 36*X^5)*hG + (X^2 + 4*X^3 + 6*X^4 + 4*X^5 + X^6)*S*h1 - (2*X^2 + 8*X^3 + 12*X^4 + 8*X^5 + 2*X^6)*derivative ℚ S*hS)
  have h := congrArg (coeff (m+6)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
