import OMAStatements.S_oeis_a097331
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
theorem OMA.solution : type_of% @OMA.S_oeis_a097331.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (4*X^2)*G = 2*X + 4*X^2 + (-2*X)*S := by
    linear_combination (1 - S)*h3 + (-1 + G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-16*X^3 + 64*X^5)*derivative ℚ G + (-16*X^2)*G = -16*X^2 - 32*X^3 := by
    linear_combination (-4*X + 16*X^3)*h2 - (-4 + 32*X^2)*hG + (4*X^2)*S*h1 - (8*X^2)*derivative ℚ S*hS
  have key : 16*(X*derivative ℚ G) + 16*(X*(X*derivative ℚ G)) - 64*(X^2*(X*derivative ℚ G)) - 64*(X^3*(X*derivative ℚ G)) + 16*G + 16*(X*G) = 16 + 48*X + 32*X^2 := by
    refine mul_left_cancel₀ (a := X^2) (pow_ne_zero _ X_ne_zero) ?_
    linear_combination (-1 - X)*T
  have h := congrArg (coeff (m+3)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(16)
