import OMAStatements.S_oeis_a182879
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
theorem OMA.solution : type_of% @OMA.S_oeis_a182879.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-1 + 6*X - 9*X^2 + 2*X^3 - 18*X^4 + 30*X^5 + 7*X^6 + 30*X^7 - 18*X^8 + 2*X^9 - 9*X^10 + 6*X^11 - X^12)*G = 0 + (-X + 2*X^2 - X^3 + 7*X^4 - X^5 + 3*X^6 - 4*X^7 + X^8)*S := by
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
  have T : (2*X - 20*X^2 + 74*X^3 - 142*X^4 + 270*X^5 - 614*X^6 + 820*X^7 - 998*X^8 + 2074*X^9 - 1920*X^10 + 1718*X^11 - 3790*X^12 + 1866*X^13 - 2298*X^14 + 2980*X^15 - 1474*X^16 + 1310*X^17 - 1288*X^18 + 634*X^19 - 330*X^20 + 242*X^21 - 110*X^22 + 24*X^23 - 2*X^24)*derivative ℚ G + (-2 + 14*X - 40*X^2 + 126*X^3 - 388*X^4 + 486*X^5 - 306*X^6 + 1120*X^7 - 1038*X^8 - 274*X^9 - 1140*X^10 - 566*X^11 + 572*X^12 - 1134*X^13 + 1762*X^14 - 1272*X^15 + 1598*X^16 - 1542*X^17 + 876*X^18 - 602*X^19 + 456*X^20 - 206*X^21 + 46*X^22 - 4*X^23)*G = 0 := by
    linear_combination (-2*X + 8*X^2 - 8*X^3 + 18*X^4 - 38*X^5 + 4*X^6 - 48*X^7 + 30*X^8 - 10*X^9 + 20*X^10 - 12*X^11 + 2*X^12)*h2 - (-2 + 14*X - 22*X^2 + 68*X^3 - 162*X^4 + 22*X^5 - 286*X^6 + 204*X^7 - 74*X^8 + 166*X^9 - 110*X^10 + 20*X^11)*hG + (X^2 - 4*X^3 + 6*X^4 - 18*X^5 + 31*X^6 - 24*X^7 + 71*X^8 - 38*X^9 + 55*X^10 - 64*X^11 + 31*X^12 - 26*X^13 + 22*X^14 - 8*X^15 + X^16)*S*h1 - (2*X^2 - 8*X^3 + 12*X^4 - 36*X^5 + 62*X^6 - 48*X^7 + 142*X^8 - 76*X^9 + 110*X^10 - 128*X^11 + 62*X^12 - 52*X^13 + 44*X^14 - 16*X^15 + 2*X^16)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 620*(X^2*derivative ℚ (derivative ℚ G)) - 1764*(X*(X^2*derivative ℚ (derivative ℚ G))) + 428*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 716*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 1668*(X^4*(X^2*derivative ℚ (derivative ℚ G))) - 524*(X^5*(X^2*derivative ℚ (derivative ℚ G))) - 1562*(X*derivative ℚ G) + 2398*(X*(X*derivative ℚ G)) - 3666*(X^2*(X*derivative ℚ G)) - 5930*(X^3*(X*derivative ℚ G)) + 7750*(X^4*(X*derivative ℚ G)) - 2866*(X^5*(X*derivative ℚ G)) + 1562*G - 1432*(X*G) - 2398*(X^2*G) - 5288*(X^3*G) + 5770*(X^4*G) - 2588*(X^5*G) = 0 := by
    refine mul_left_cancel₀ (a := -1 + 10*X - 37*X^2 + 71*X^3 - 135*X^4 + 307*X^5 - 410*X^6 + 499*X^7 - 1037*X^8 + 960*X^9 - 859*X^10 + 1895*X^11 - 933*X^12 + 1149*X^13 - 1490*X^14 + 737*X^15 - 655*X^16 + 644*X^17 - 317*X^18 + 165*X^19 - 121*X^20 + 55*X^21 - 12*X^22 + X^23) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (781 - 5229*X + 1209*X^2 - 5719*X^3 + 14403*X^4 - 5379*X^5)*T + (-310*X + 882*X^2 - 214*X^3 + 358*X^4 - 834*X^5 + 262*X^6)*T1
  have h := congrArg (coeff (m+5)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(2)
