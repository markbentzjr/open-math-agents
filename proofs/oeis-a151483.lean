import OMAStatements.S_oeis_a151483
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
theorem OMA.solution : type_of% @OMA.S_oeis_a151483.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (32*X^3)*G = -1 + 8*X - 4*X^2 + (1 - 6*X)*S := by
    linear_combination (1)*h3
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (64*X^3 - 640*X^4 + 768*X^5 + 4608*X^6)*derivative ℚ G + (192*X^2 - 1408*X^3 + 768*X^4 + 4608*X^5)*G = 192*X^2 - 1152*X^3 := by
    linear_combination (2 - 20*X + 24*X^2 + 144*X^3)*h2 - (-16 + 48*X + 288*X^2)*hG + (1 - 12*X + 36*X^2)*S*h1 - (2 - 24*X + 72*X^2)*derivative ℚ S*hS
  have key : 64*(X*derivative ℚ G) - 256*(X*(X*derivative ℚ G)) - 768*(X^2*(X*derivative ℚ G)) + 192*G - 256*(X*G) - 768*(X^2*G) = 192 := by
    refine mul_left_cancel₀ (a := X^2*(-1 + 6*X)) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun z => by simpa [e] using congrArg constantCoeff z)) ?_
    linear_combination (-1)*T
  have h := congrArg (coeff (m+2)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(64)
