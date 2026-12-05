import OMAStatements.S_oeis_a118447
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
theorem OMA.solution : type_of% @OMA.S_oeis_a118447.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-8 + 160*X - 1280*X^2 + 5120*X^3 - 10240*X^4 + 8192*X^5)*G = 8*X - 96*X^2 + 384*X^3 - 512*X^4 + (-8*X + 48*X^2 - 256*X^4)*S := by
    linear_combination (-S + 8*X*S - 16*X^2*S)*h3 + (8*G + 3*S - 2*S^2 + 8*S^2*G - S^3 + 8*S^4*G + 8*X - 128*X*G - 20*X*S + 16*X*S^2 - 96*X*S^2*G + 8*X*S^3 - 64*X*S^4*G - 64*X^2 + 768*X^2*G + 16*X^2*S - 32*X^2*S^2 + 384*X^2*S^2*G - 16*X^2*S^3 + 128*X^2*S^4*G + 128*X^3 - 2048*X^3*G + 64*X^3*S - 512*X^3*S^2*G + 2048*X^4*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have t3 (i : ℕ) : coeff i (X^3 * derivative ℚ (derivative ℚ (derivative ℚ G))) = i * (i - 1) * (i - 2) * coeff i G := by
    rcases i with _ | _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (128*X - 3840*X^2 + 49152*X^3 - 344064*X^4 + 1376256*X^5 - 2752512*X^6 + 12582912*X^8 - 25165824*X^9 + 16777216*X^10)*derivative ℚ G + (-128 + 2304*X - 7680*X^2 - 129024*X^3 + 1548288*X^4 - 7569408*X^5 + 19267584*X^6 - 23592960*X^7 + 6291456*X^8 + 8388608*X^9)*G = 512*X^2 - 10752*X^3 + 92160*X^4 - 409600*X^5 + 983040*X^6 - 1179648*X^7 + 524288*X^8 := by
    linear_combination (-16*X + 160*X^2 - 384*X^3 - 512*X^4 + 2048*X^5)*h2 - (-16 + 288*X - 960*X^2 - 2048*X^3 + 9216*X^4)*hG + (64*X^2 - 768*X^3 + 2304*X^4 + 4096*X^5 - 24576*X^6 + 65536*X^8)*S*h1 - (128*X^2 - 1536*X^3 + 4608*X^4 + 8192*X^5 - 49152*X^6 + 131072*X^8)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have T2 := congrArg (derivative ℚ) T1
  simp [e, Derivation.leibniz] at T2
  simp only [map_ofNat] at T2
  have key : -128*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G))) + 1024*(X*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 2048*(X^2*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) + 128*(X^2*derivative ℚ (derivative ℚ G)) + 2816*(X*(X^2*derivative ℚ (derivative ℚ G))) - 13312*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 256*(X*derivative ℚ G) - 256*(X*(X*derivative ℚ G)) - 16384*(X^2*(X*derivative ℚ G)) + 256*G + 256*(X*G) - 2048*(X^2*G) = 0 := by
    refine mul_left_cancel₀ (a := 1 - 28*X + 324*X^2 - 1920*X^3 + 5376*X^4 - 43008*X^6 + 98304*X^7 - 262144*X^9 + 262144*X^10) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-2 + 54*X - 576*X^2 - 1792*X^3)*T + (2*X - 54*X^2 + 72*X^3 + 448*X^4)*T1 + (-X^2 + 6*X^3 - 32*X^5)*T2
  have h := congrArg (coeff (m+2)) key
  simp [e, coeff_C_mul, t, t2, t3, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(128)
