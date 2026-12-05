import OMAStatements.S_oeis_a114190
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
theorem OMA.solution : type_of% @OMA.S_oeis_a114190.main := by
  intro S c G hS _ hc h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (8*X^2 + 16*X^4 - 8*X^5)*G = 12*X^2 + 4*X^3 + (-4*X^2 + 4*X^3)*S := by
    linear_combination (12*X^2 - 4*X^2*S + 4*X^3 + 4*X^3*S)*h3 + (3*X^2*G - X^2*S*G - 2*X^3*G + 2*X^3*S*G - X^4*G - X^4*S*G)*hc + (X^2*G - 2*X^3*G + X^4*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-64*X^4 - 448*X^5 + 384*X^6 - 832*X^7 + 1472*X^8 - 512*X^9)*derivative ℚ G + (192*X^4 - 1024*X^5 - 1216*X^6 + 1664*X^7 - 768*X^8)*G = 256*X^4 - 1280*X^5 - 128*X^6 := by
    linear_combination (-8*X^2 - 56*X^3 + 64*X^4)*h2 - (-16*X - 136*X^2 + 224*X^3)*hG + (16*X^4 - 32*X^5 + 16*X^6)*S*h1 - (32*X^4 - 64*X^5 + 32*X^6)*derivative ℚ S*hS
  have key : 64*(X*derivative ℚ G) + 448*(X*(X*derivative ℚ G)) - 384*(X^2*(X*derivative ℚ G)) + 832*(X^3*(X*derivative ℚ G)) - 1472*(X^4*(X*derivative ℚ G)) + 512*(X^5*(X*derivative ℚ G)) - 192*(X*G) + 1024*(X^2*G) + 1216*(X^3*G) - 1664*(X^4*G) + 768*(X^5*G) = -256*X + 1280*X^2 + 128*X^3 := by
    refine mul_left_cancel₀ (a := X^3) (pow_ne_zero _ X_ne_zero) ?_
    linear_combination (-1)*T
  have h := congrArg (coeff (m+5)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(64)
