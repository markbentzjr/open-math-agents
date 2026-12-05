import OMAStatements.S_oeis_a125306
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

open OMA.S_oeis_a125306 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a125306.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((1 - 2 * X + 4 * X ^ 2 + 3 * X ^ 4 + (-1 - 2 * X ^ 2 - X ^ 4) * S) * (4 + 4 * X + 4 * X ^ 2 + 2 * X ^ 3 : ℚ⟦X⟧)⁻¹) = G
  have hG : (4 + 4 * X + 4 * X ^ 2 + 2 * X ^ 3)*G = 1 - 2 * X + 4 * X ^ 2 + 3 * X ^ 4 + (-1 - 2 * X ^ 2 - X ^ 4) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : 8*(X*derivative ℚ G) - 24*(X*(X*derivative ℚ G)) - 16*(X^2*(X*derivative ℚ G)) - 52*(X^3*(X*derivative ℚ G)) - 40*(X^4*(X*derivative ℚ G)) - 28*(X^5*(X*derivative ℚ G)) - 16*(X^6*(X*derivative ℚ G)) + 24*(X*G) - 32*(X^2*G) + 84*(X^3*G) + 56*(X^4*G) + 76*(X^5*G) + 24*(X^6*G) = 16*X^2 - 48*X^4 - 4*X^5 + 12*X^7 := by
    refine mul_left_cancel₀ (a := 1 + X^2) (fun z => by simpa using congrArg constantCoeff z) ?_
    linear_combination (-X)*((-2 + 8*X - 4*X^2 + 16*X^3 - 2*X^4 + 8*X^5)*h2 - (4 - 8*X + 40*X^2 - 8*X^3 + 36*X^4)*hG + (1 + 4*X^2 + 6*X^4 + 4*X^6 + X^8)*S*h1 - (2 + 8*X^2 + 12*X^4 + 8*X^6 + 2*X^8)*derivative ℚ S*hS)
  have h := congrArg (coeff (m+8)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
