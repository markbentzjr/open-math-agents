import OMAStatements.S_oeis_a067299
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

open OMA.S_oeis_a067299 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a067299.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 16 * X := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((7 + 33 * X + 48 * X ^ 2 + 20 * X ^ 3 + (-3 - 15 * X - 24 * X ^ 2 - 12 * X ^ 3) * S) * (2 + 16 * X + 48 * X ^ 2 + 64 * X ^ 3 + 32 * X ^ 4 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 + 16 * X + 48 * X ^ 2 + 64 * X ^ 3 + 32 * X ^ 4)*G = 7 + 33 * X + 48 * X ^ 2 + 20 * X ^ 3 + (-3 - 15 * X - 24 * X ^ 2 - 12 * X ^ 3) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-12 + 36*X + 1632*X^2 + 11184*X^3 + 37440*X^4 + 71616*X^5 + 79872*X^6 + 48384*X^7 + 12288*X^8)*derivative ℚ G + (-132 - 1056*X - 2448*X^2 + 1920*X^3 + 18240*X^4 + 32256*X^5 + 23808*X^6 + 6144*X^7)*G = -324 - 3360*X - 14160*X^2 - 30720*X^3 - 35520*X^4 - 19968*X^5 - 3840*X^6 := by
    linear_combination (-6 + 66*X + 432*X^2 + 744*X^3 + 384*X^4)*h2 - (18 + 624*X + 1848*X^2 + 1344*X^3)*hG + (9 + 90*X + 369*X^2 + 792*X^3 + 936*X^4 + 576*X^5 + 144*X^6)*S*h1 - (18 + 180*X + 738*X^2 + 1584*X^3 + 1872*X^4 + 1152*X^5 + 288*X^6)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 204*(X^2*derivative ℚ (derivative ℚ G)) - 2856*(X*(X^2*derivative ℚ (derivative ℚ G))) - 6528*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 120*(X*derivative ℚ G) - 2088*(X*(X*derivative ℚ G)) - 26688*(X^2*(X*derivative ℚ G)) + 1320*(X*G) - 8448*(X^2*G) = 3240*X := by
    refine mul_left_cancel₀ (a := 1 + 13*X + 72*X^2 + 220*X^3 + 400*X^4 + 432*X^5 + 256*X^6 + 64*X^7) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-10*X + 150*X^2)*T + (-17*X^2 - 34*X^3)*T1
  have h := congrArg (coeff (m+2)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(12)
