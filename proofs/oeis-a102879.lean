import OMAStatements.S_oeis_a102879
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
theorem OMA.solution : type_of% @OMA.S_oeis_a102879.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-1 + 4*X - 2*X^2 + 4*X^3 - X^4)*G = 0 + (-1 + X^2)*S := by
    linear_combination (-S)*h3 + (G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (2 - 16*X + 38*X^2 - 32*X^3 + 36*X^4 - 36*X^6 + 32*X^7 - 38*X^8 + 16*X^9 - 2*X^10)*derivative ℚ G + (-4 + 24*X - 64*X^2 + 136*X^3 - 120*X^4 + 136*X^5 - 64*X^6 + 24*X^7 - 4*X^8)*G = 0 := by
    linear_combination (-2 + 8*X - 2*X^2 + 2*X^4 - 8*X^5 + 2*X^6)*h2 - (4 - 8*X^2 + 8*X^3 - 28*X^4 + 8*X^5)*hG + (1 - 2*X^2 + X^4)*S*h1 - (2 - 4*X^2 + 2*X^4)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 2*(X^2*derivative ℚ (derivative ℚ G)) - 8*(X*(X^2*derivative ℚ (derivative ℚ G))) + 4*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 8*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 2*(X^4*(X^2*derivative ℚ (derivative ℚ G))) - 4*(X*derivative ℚ G) + 4*(X*(X*derivative ℚ G)) + 4*(X^2*(X*derivative ℚ G)) - 20*(X^3*(X*derivative ℚ G)) + 8*(X^4*(X*derivative ℚ G)) + 8*(X*G) - 8*(X^2*G) + 8*(X^3*G) = 0 := by
    refine mul_left_cancel₀ (a := -1 + 8*X - 19*X^2 + 16*X^3 - 18*X^4 + 18*X^6 - 16*X^7 + 19*X^8 - 8*X^9 + X^10) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (2*X - 12*X^2 + 8*X^3 - 20*X^4 + 6*X^5)*T + (-X^2 + 4*X^3 - 2*X^4 + 4*X^5 - X^6)*T1
  have h := congrArg (coeff (m+4)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(2)
