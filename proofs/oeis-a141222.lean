import OMAStatements.S_oeis_a141222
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
theorem OMA.solution : type_of% @OMA.S_oeis_a141222.main := by
  intro S G hS _ h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (-2*X^2 + 24*X^3 - 96*X^4 + 128*X^5)*G = X - 12*X^2 + 48*X^3 - 64*X^4 + (-X + 8*X^2 - 20*X^3 + 16*X^4)*S := by
    linear_combination (-X*S + 4*X^2*S)*h3 + (X - 8*X^2 + 2*X^2*G + 16*X^3 - 16*X^3*G + 32*X^4*G)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (4*X^3 - 96*X^4 + 976*X^5 - 5440*X^6 + 17920*X^7 - 34816*X^8 + 36864*X^9 - 16384*X^10)*derivative ℚ G + (4*X^2 - 104*X^3 + 1104*X^4 - 6176*X^5 + 19456*X^6 - 33792*X^7 + 28672*X^8 - 8192*X^9)*G = 4*X^2 - 64*X^3 + 368*X^4 - 768*X^5 - 512*X^6 + 4096*X^7 - 4096*X^8 := by
    linear_combination (-2*X + 24*X^2 - 104*X^3 + 192*X^4 - 128*X^5)*h2 - (-2 + 44*X - 280*X^2 + 688*X^3 - 576*X^4)*hG + (X^2 - 16*X^3 + 104*X^4 - 352*X^5 + 656*X^6 - 640*X^7 + 256*X^8)*S*h1 - (2*X^2 - 32*X^3 + 208*X^4 - 704*X^5 + 1312*X^6 - 1280*X^7 + 512*X^8)*derivative ℚ S*hS
  have key : 4*(X*derivative ℚ G) - 24*(X*(X*derivative ℚ G)) + 32*(X^2*(X*derivative ℚ G)) + 4*G - 32*(X*G) + 16*(X^2*G) = 4 + 8*X := by
    refine mul_left_cancel₀ (a := X^2*(-1 + 18*X - 128*X^2 + 448*X^3 - 768*X^4 + 512*X^5)) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun z => by simpa [e] using congrArg constantCoeff z)) ?_
    linear_combination (-1)*T
  have h := congrArg (coeff (m+2)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
