import OMAStatements.S_oeis_a135925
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
theorem OMA.solution : type_of% @OMA.S_oeis_a135925.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (1)*G = 16*X - 216*X^2 + 1056*X^3 - 2152*X^4 + 1240*X^5 + 1024*X^6 - 824*X^7 - 160*X^8 + 16*X^9 + (-16*X + 184*X^2 - 720*X^3 + 1016*X^4 - 72*X^5 - 640*X^6 + 72*X^7 + 48*X^8)*S := by
    linear_combination (1)*h3 + (-1 + 2*S - S^2 + 24*X - 24*X*S + 8*X*S^2 - 161*X^2 + 94*X^2*S - 21*X^2*S^2 + 405*X^3 - 134*X^3*S + 17*X^3*S^2 - 306*X^4 + 20*X^4*S + 6*X^4*S^2 - 165*X^5 + 70*X^5*S - 9*X^5*S^2 + 188*X^6 - 12*X^6*S + 32*X^7)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-32*X + 496*X^2 - 2912*X^3 + 7792*X^4 - 8272*X^5 - 704*X^6 + 5264*X^7 - 480*X^8 - 384*X^9)*derivative ℚ G + (32 - 928*X + 8000*X^2 - 28288*X^3 + 37296*X^4 + 4512*X^5 - 34288*X^6 + 3552*X^7 + 3264*X^8)*G = 2560*X^6 - 32768*X^7 + 133632*X^8 - 113664*X^9 - 366592*X^10 + 374784*X^11 + 573952*X^12 - 169984*X^13 - 456192*X^14 - 219136*X^15 - 43008*X^16 - 3072*X^17 := by
    linear_combination (-32*X + 496*X^2 - 2912*X^3 + 7792*X^4 - 8272*X^5 - 704*X^6 + 5264*X^7 - 480*X^8 - 384*X^9)*h2 - (-32 + 928*X - 8000*X^2 + 28288*X^3 - 37296*X^4 - 4512*X^5 + 34288*X^6 - 3552*X^7 - 3264*X^8)*hG + (256*X^2 - 5888*X^3 + 56896*X^4 - 297472*X^5 + 894592*X^6 - 1469056*X^7 + 898112*X^8 + 800256*X^9 - 1381312*X^10 + 169344*X^11 + 496768*X^12 - 99072*X^13 - 56256*X^14 + 6912*X^15 + 2304*X^16)*S*h1 - (512*X^2 - 11776*X^3 + 113792*X^4 - 594944*X^5 + 1789184*X^6 - 2938112*X^7 + 1796224*X^8 + 1600512*X^9 - 2762624*X^10 + 338688*X^11 + 993536*X^12 - 198144*X^13 - 112512*X^14 + 13824*X^15 + 4608*X^16)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 491440511846336*(X^2*derivative ℚ (derivative ℚ G)) - 4660206493505776*(X*(X^2*derivative ℚ (derivative ℚ G))) + 12889133866463664*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 6288923706486496*(X^3*(X^2*derivative ℚ (derivative ℚ G))) - 8626002485764992*(X^4*(X^2*derivative ℚ (derivative ℚ G))) - 6445427291856064*(X*derivative ℚ G) + 61950751390648320*(X*(X*derivative ℚ G)) - 174533590093518336*(X^2*(X*derivative ℚ G)) + 88690053176554592*(X^3*(X*derivative ℚ G)) + 125072513364519744*(X^4*(X*derivative ℚ G)) + 6445427291856064*G - 135695126010854112*(X*G) + 545680061003687904*(X^2*G) - 358883161104888224*(X^3*G) - 513208705130899584*(X^4*G) = 279742737662243840*X^6 - 1539251000445800448*X^7 + 429773626648384512*X^8 + 4278586214424251392*X^9 + 1720355776173256704*X^10 - 1312469693664033792*X^11 - 906045043313804288*X^12 - 138052221204820992*X^13 := by
    refine mul_left_cancel₀ (a := -2 + 23*X - 90*X^2 + 127*X^3 - 9*X^4 - 80*X^5 + 9*X^6 + 6*X^7) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-402839205741004 + 2321995202932296*X - 1957174124880766*X^2 - 2021648665740660*X^3)*T + (30715031990396*X - 168402777882527*X^2 + 131959755123871*X^3 + 134781288840078*X^4)*T1
  have h := congrArg (coeff (m+14)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(16)
