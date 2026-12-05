import OMAStatements.S_oeis_a102882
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
theorem OMA.solution : type_of% @OMA.S_oeis_a102882.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-1 - 4*X - 2*X^2 + 12*X^3 + 15*X^4)*G = 0 + (-1 - 2*X)*S := by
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
  have T : (2 + 20*X + 72*X^2 + 64*X^3 - 276*X^4 - 824*X^5 - 504*X^6 + 1056*X^7 + 1890*X^8 + 900*X^9)*derivative ℚ G + (-4*X - 52*X^2 - 236*X^3 - 420*X^4 + 84*X^5 + 1428*X^6 + 1980*X^7 + 900*X^8)*G = 0 := by
    linear_combination (-2 - 12*X - 20*X^2 + 16*X^3 + 78*X^4 + 60*X^5)*h2 - (-8 - 28*X + 20*X^2 + 180*X^3 + 180*X^4)*hG + (1 + 4*X + 4*X^2)*S*h1 - (2 + 8*X + 8*X^2)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 2*(X^2*derivative ℚ (derivative ℚ G)) + 8*(X*(X^2*derivative ℚ (derivative ℚ G))) + 4*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 24*(X^3*(X^2*derivative ℚ (derivative ℚ G))) - 30*(X^4*(X^2*derivative ℚ (derivative ℚ G))) + 4*(X*derivative ℚ G) + 28*(X*(X*derivative ℚ G)) + 20*(X^2*(X*derivative ℚ G)) - 156*(X^3*(X*derivative ℚ G)) - 240*(X^4*(X*derivative ℚ G)) - 12*(X^2*G) - 120*(X^3*G) - 180*(X^4*G) = 0 := by
    refine mul_left_cancel₀ (a := 1 + 10*X + 36*X^2 + 32*X^3 - 138*X^4 - 412*X^5 - 252*X^6 + 528*X^7 + 945*X^8 + 450*X^9) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (2*X + 4*X^2 + 12*X^4 + 30*X^5)*T + (X^2 + 4*X^3 + 2*X^4 - 12*X^5 - 15*X^6)*T1
  have h := congrArg (coeff (m+4)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(2)
