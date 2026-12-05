import OMAStatements.S_oeis_a190788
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

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190788.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-1 + 2*X + 4*X^2 - 8*X^3 + 4*X^4)*G = -1 + 2*X + 3*X^2 - 8*X^3 + 4*X^4 + (-X + X^2)*S := by
    linear_combination (S + X - X*S)*h3 + (-1 + G + 2*X - 2*X*G - X^2 + X^2*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (2*X - 6*X^2 - 12*X^3 + 48*X^4 - 8*X^5 - 88*X^6 + 96*X^7 - 32*X^8)*derivative ℚ G + (-2 + 4*X + 4*X^2 - 8*X^3 - 8*X^4 - 16*X^5 + 64*X^6 - 32*X^7)*G = -2 + 4*X + 6*X^2 - 8*X^3 - 8*X^4 - 24*X^5 + 64*X^6 - 32*X^7 := by
    linear_combination (-2*X + 2*X^2 + 8*X^3 - 8*X^4)*h2 - (-2 + 4*X + 16*X^2 - 24*X^3)*hG + (X^2 - 2*X^3 + X^4)*S*h1 - (2*X^2 - 4*X^3 + 2*X^4)*derivative ℚ S*hS
  have key : -2*(X*derivative ℚ G) + 6*(X*(X*derivative ℚ G)) + 12*(X^2*(X*derivative ℚ G)) - 48*(X^3*(X*derivative ℚ G)) + 8*(X^4*(X*derivative ℚ G)) + 88*(X^5*(X*derivative ℚ G)) - 96*(X^6*(X*derivative ℚ G)) + 32*(X^7*(X*derivative ℚ G)) + 2*G - 4*(X*G) - 4*(X^2*G) + 8*(X^3*G) + 8*(X^4*G) + 16*(X^5*G) - 64*(X^6*G) + 32*(X^7*G) = 2 - 4*X - 6*X^2 + 8*X^3 + 8*X^4 + 24*X^5 - 64*X^6 + 32*X^7 := by
    linear_combination (-1)*T
  have h := congrArg (coeff (m+8)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(2)
