import OMAStatements.S_oeis_a174783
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
theorem OMA.solution : type_of% @OMA.S_oeis_a174783.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-2 + 12*X^2 - 18*X^4 + 8*X^6)*G = 1 - 5*X^2 + 4*X^4 + (-1 - 2*X + X^2 + 2*X^3)*S := by
    linear_combination (-S + X^2*S)*h3 + (1 + 2*G - X^2 - 4*X^2*G + 2*X^4*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (4 + 8*X - 44*X^2 - 88*X^3 + 172*X^4 + 344*X^5 - 292*X^6 - 584*X^7 + 224*X^8 + 448*X^9 - 64*X^10 - 128*X^11)*derivative ℚ G + (-8 - 24*X + 40*X^2 + 192*X^3 + 40*X^4 - 504*X^5 - 424*X^6 + 528*X^7 + 608*X^8 - 192*X^9 - 256*X^10)*G = 4 + 8*X - 24*X^2 - 48*X^3 + 36*X^4 + 72*X^5 - 16*X^6 - 32*X^7 := by
    linear_combination (-2 - 4*X + 10*X^2 + 20*X^3 - 8*X^4 - 16*X^5)*h2 - (-4 + 12*X + 44*X^2 - 24*X^3 - 64*X^4)*hG + (1 + 4*X + 2*X^2 - 8*X^3 - 7*X^4 + 4*X^5 + 4*X^6)*S*h1 - (2 + 8*X + 4*X^2 - 16*X^3 - 14*X^4 + 8*X^5 + 8*X^6)*derivative ℚ S*hS
  have key : 4*(X*derivative ℚ G) - 20*(X^2*(X*derivative ℚ G)) + 16*(X^4*(X*derivative ℚ G)) - 8*(X*G) - 8*(X^2*G) + 8*(X^3*G) + 32*(X^4*G) = 4*X := by
    refine mul_left_cancel₀ (a := -1 - 2*X + 6*X^2 + 12*X^3 - 9*X^4 - 18*X^5 + 4*X^6 + 8*X^7) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-X)*T
  have h := congrArg (coeff (m+4)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
