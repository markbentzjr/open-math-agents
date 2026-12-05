import OMAStatements.S_oeis_a182887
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

set_option maxHeartbeats 1000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a182887.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-1 + 6*X - 9*X^2 + 2*X^3 - 18*X^4 + 30*X^5 + 7*X^6 + 30*X^7 - 18*X^8 + 2*X^9 - 9*X^10 + 6*X^11 - X^12)*G = 0 + (-X + 2*X^2 + 3*X^3 - X^4 - 5*X^5 - 5*X^6 + X^8)*S := by
    linear_combination (-S + 2*X*S + X^2*S + 2*X^3*S - X^4*S)*h3 + (G - 4*X*G + 2*X^2*G + 11*X^4*G + 2*X^6*G - 4*X^7*G + X^8*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (2*X - 20*X^2 + 66*X^3 - 62*X^4 - 10*X^5 - 214*X^6 + 380*X^7 + 378*X^8 + 74*X^9 - 1120*X^10 - 1202*X^11 + 290*X^12 + 1634*X^13 + 1782*X^14 + 60*X^15 - 674*X^16 - 690*X^17 + 88*X^18 + 194*X^19 + 70*X^20 - 38*X^21 - 30*X^22 + 16*X^23 - 2*X^24)*derivative ℚ G + (-2 + 14*X - 16*X^2 - 90*X^3 + 284*X^4 - 354*X^5 + 486*X^6 - 944*X^7 + 1362*X^8 - 994*X^9 + 612*X^10 - 1790*X^11 + 572*X^12 + 90*X^13 + 10*X^14 - 552*X^15 - 802*X^16 + 522*X^17 + 84*X^18 + 238*X^19 - 216*X^20 + 10*X^21 + 22*X^22 - 4*X^23)*G = 0 := by
    linear_combination (-2*X + 8*X^2 - 14*X^4 - 22*X^5 + 4*X^6 + 40*X^7 + 30*X^8 + 6*X^9 - 12*X^10 - 4*X^11 + 2*X^12)*h2 - (-2 + 14*X + 2*X^2 - 52*X^3 - 90*X^4 + 22*X^5 + 242*X^6 + 204*X^7 + 46*X^8 - 98*X^9 - 38*X^10 + 20*X^11)*hG + (X^2 - 4*X^3 - 2*X^4 + 14*X^5 + 15*X^6 - 16*X^7 - 49*X^8 - 22*X^9 + 39*X^10 + 56*X^11 + 23*X^12 - 10*X^13 - 10*X^14 + X^16)*S*h1 - (2*X^2 - 8*X^3 - 4*X^4 + 28*X^5 + 30*X^6 - 32*X^7 - 98*X^8 - 44*X^9 + 78*X^10 + 112*X^11 + 46*X^12 - 20*X^13 - 20*X^14 + 2*X^16)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 364*(X^2*derivative ℚ (derivative ℚ G)) - 460*(X*(X^2*derivative ℚ (derivative ℚ G))) - 900*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 996*(X^3*(X^2*derivative ℚ (derivative ℚ G))) - 172*(X^4*(X^2*derivative ℚ (derivative ℚ G))) + 268*(X^5*(X^2*derivative ℚ (derivative ℚ G))) - 558*(X*derivative ℚ G) - 1358*(X*(X*derivative ℚ G)) - 1294*(X^2*(X*derivative ℚ G)) - 5030*(X^3*(X*derivative ℚ G)) + 370*(X^4*(X*derivative ℚ G)) + 2026*(X^5*(X*derivative ℚ G)) + 558*G + 848*(X*G) + 2182*(X^2*G) - 3024*(X^3*G) + 3862*(X^4*G) + 2444*(X^5*G) = 0 := by
    refine mul_left_cancel₀ (a := -1 + 10*X - 33*X^2 + 31*X^3 + 5*X^4 + 107*X^5 - 190*X^6 - 189*X^7 - 37*X^8 + 560*X^9 + 601*X^10 - 145*X^11 - 817*X^12 - 891*X^13 - 30*X^14 + 337*X^15 + 345*X^16 - 44*X^17 - 97*X^18 - 35*X^19 + 19*X^20 + 15*X^21 - 8*X^22 + X^23) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (279 - 1687*X - 3461*X^2 - 6325*X^3 - 679*X^4 + 2471*X^5)*T + (-182*X + 230*X^2 + 450*X^3 + 498*X^4 + 86*X^5 - 134*X^6)*T1
  have h := congrArg (coeff (m+5)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(2)
