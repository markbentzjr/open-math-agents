import OMAStatements.S_oeis_a117187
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
theorem OMA.solution : type_of% @OMA.S_oeis_a117187.main := by
  intro S c G hS _ hc h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-4*X^6 + 16*X^8)*G = 2*X^2 + 2*X^3 - 8*X^4 - 8*X^5 + (-2*X^2 - 2*X^3 + 4*X^4 + 4*X^5)*S := by
    linear_combination (2*X^4 - 2*X^4*S - 8*X^6)*h3 + (X^2 - X^2*S + X^3 - X^3*S - 4*X^4 + X^4*S*G - X^4*S^2*G - 4*X^5 - 4*X^6*S*G)*hc + (X^2 + X^3 + X^4*S*G + 4*X^6*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (16*X^8 + 16*X^9 - 160*X^10 - 160*X^11 + 512*X^12 + 512*X^13 - 512*X^14 - 512*X^15)*derivative ℚ G + (64*X^7 + 48*X^8 - 640*X^9 - 480*X^10 + 1920*X^11 + 1408*X^12 - 1536*X^13 - 1024*X^14)*G = 64*X^7 + 128*X^8 - 192*X^9 - 512*X^10 - 256*X^11 := by
    linear_combination (-4*X^2 - 4*X^3 + 24*X^4 + 24*X^5 - 32*X^6 - 32*X^7)*h2 - (-8*X - 12*X^2 + 80*X^3 + 104*X^4 - 160*X^5 - 192*X^6)*hG + (4*X^4 + 8*X^5 - 12*X^6 - 32*X^7 + 32*X^9 + 16*X^10)*S*h1 - (8*X^4 + 16*X^5 - 24*X^6 - 64*X^7 + 64*X^9 + 32*X^10)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 496*(X^2*derivative ℚ (derivative ℚ G)) + 592*(X*(X^2*derivative ℚ (derivative ℚ G))) - 1984*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 2368*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 2288*(X*derivative ℚ G) + 2160*(X*(X*derivative ℚ G)) - 15104*(X^2*(X*derivative ℚ G)) - 15744*(X^3*(X*derivative ℚ G)) - 768*G - 1520*(X*G) - 19840*(X^2*G) - 17280*(X^3*G) = -768 := by
    refine mul_left_cancel₀ (a := X^7*(-1 - X + 10*X^2 + 10*X^3 - 32*X^4 - 32*X^5 + 32*X^6 + 32*X^7)) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun z => by simpa [e] using congrArg constantCoeff z)) ?_
    linear_combination (229 + 309*X - 1164*X^2 - 1532*X^3)*T + (-31*X - 37*X^2 + 124*X^3 + 148*X^4)*T1
  have h := congrArg (coeff (m+3)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(16)
