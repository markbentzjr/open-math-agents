import OMAStatements.S_oeis_a104625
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
theorem OMA.solution : type_of% @OMA.S_oeis_a104625.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-1 + 4*X + X^4)*G = -X^2 + (-1)*S := by
    linear_combination (-S - X^2)*h3 + (G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (2 - 16*X + 32*X^2 - 2*X^4 + 8*X^5)*derivative ℚ G + (-4 + 16*X - 8*X^3 + 28*X^4)*G = 4*X - 12*X^2 := by
    linear_combination (-2 + 8*X)*h2 - (4)*hG + (1)*S*h1 - (2)*derivative ℚ S*hS
  have key : 2*(X*derivative ℚ G) + 2*(X*(X*derivative ℚ G)) - 112*(X^2*(X*derivative ℚ G)) + 288*(X^3*(X*derivative ℚ G)) - 2*(X^4*(X*derivative ℚ G)) - 10*(X^5*(X*derivative ℚ G)) + 72*(X^6*(X*derivative ℚ G)) - 4*(X*G) - 20*(X^2*G) + 144*(X^3*G) - 8*(X^4*G) - 44*(X^5*G) + 252*(X^6*G) = 4*X^2 + 24*X^3 - 108*X^4 := by
    linear_combination (X + 9*X^2)*T
  have h := congrArg (coeff (m+6)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(2)
