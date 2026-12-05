import OMAStatements.S_oeis_a190171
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
theorem OMA.solution : type_of% @OMA.S_oeis_a190171.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (4*X^2 + 4*X^3 - 4*X^4 + 4*X^5 + 4*X^6)*G = 2 - 2*X + 2*X^2 + 4*X^3 + (-2)*S := by
    linear_combination (1 - S - X + X^2 + 2*X^3)*h3 + (G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-16*X^2 + 16*X^3 + 64*X^4 + 16*X^6 + 64*X^8 + 16*X^9 - 16*X^10)*derivative ℚ G + (-32*X + 160*X^3 - 144*X^4 + 48*X^5 + 144*X^6 + 224*X^7 + 96*X^8 - 64*X^9)*G = -32*X - 48*X^2 + 112*X^3 + 32*X^4 + 48*X^5 - 16*X^6 := by
    linear_combination (-4 + 8*X + 4*X^2 + 8*X^3 - 4*X^4)*h2 - (4 + 4*X + 12*X^2 - 8*X^3)*hG + (4)*S*h1 - (8)*derivative ℚ S*hS
  have key : 16*(X*derivative ℚ G) - 16*(X*(X*derivative ℚ G)) - 64*(X^2*(X*derivative ℚ G)) - 16*(X^4*(X*derivative ℚ G)) - 64*(X^6*(X*derivative ℚ G)) - 16*(X^7*(X*derivative ℚ G)) + 16*(X^8*(X*derivative ℚ G)) + 32*G - 160*(X^2*G) + 144*(X^3*G) - 48*(X^4*G) - 144*(X^5*G) - 224*(X^6*G) - 96*(X^7*G) + 64*(X^8*G) = 32 + 48*X - 112*X^2 - 32*X^3 - 48*X^4 + 16*X^5 := by
    refine mul_left_cancel₀ (a := X) X_ne_zero ?_
    linear_combination (-1)*T
  have h := congrArg (coeff (m+8)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(16)
