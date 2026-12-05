import OMAStatements.S_oeis_a117186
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
theorem OMA.solution : type_of% @OMA.S_oeis_a117186.main := by
  intro S c G hS _ hc h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (4*X^3 - 8*X^4 - 16*X^5 + 32*X^6)*G = 2*X^2 + 2*X^3 - 8*X^4 - 8*X^5 + (-2*X^2 + 2*X^3 + 4*X^4)*S := by
    linear_combination (2*X^3 + 2*X^3*S - 4*X^4*S - 8*X^5)*h3 + (X + X*S + X^2 - X^2*S + X^2*S*G + X^2*S^2*G - 4*X^3 - 2*X^3*S - 2*X^3*S^2*G - 4*X^4 - 4*X^4*S*G)*hc + (-X + X^2 - X^2*S*G + 2*X^3 - 4*X^3*G + 2*X^3*S*G + 8*X^4*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-16*X^5 + 48*X^6 + 128*X^7 - 448*X^8 - 256*X^9 + 1280*X^10 - 1024*X^12)*derivative ℚ G + (-16*X^4 + 64*X^5 + 128*X^6 - 704*X^7 + 2048*X^9 - 1024*X^10 - 1024*X^11)*G = -16*X^4 + 112*X^6 + 32*X^7 - 192*X^8 - 128*X^9 := by
    linear_combination (-4*X^2 + 4*X^3 + 24*X^4 - 16*X^5 - 32*X^6)*h2 - (-8*X + 12*X^2 + 80*X^3 - 64*X^4 - 160*X^5)*hG + (4*X^4 - 8*X^5 - 12*X^6 + 16*X^7 + 16*X^8)*S*h1 - (8*X^4 - 16*X^5 - 24*X^6 + 32*X^7 + 32*X^8)*derivative ℚ S*hS
  have key : -16*(X*derivative ℚ G) + 16*(X*(X*derivative ℚ G)) + 96*(X^2*(X*derivative ℚ G)) - 64*(X^3*(X*derivative ℚ G)) - 128*(X^4*(X*derivative ℚ G)) - 16*G + 32*(X*G) + 128*(X^2*G) - 192*(X^3*G) - 128*(X^4*G) = -16 - 32*X - 16*X^2 := by
    refine mul_left_cancel₀ (a := X^4*(1 - 2*X - 4*X^2 + 8*X^3)) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun z => by simpa [e] using congrArg constantCoeff z)) ?_
    linear_combination (1)*T
  have h := congrArg (coeff (m+4)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(16)
