import OMAStatements.S_oeis_a191786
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

open OMA.S_oeis_a191786 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191786.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 2 * X ^ 2 - 3 * X ^ 4 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (1 + X + X ^ 2) * S) * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3)*G = -1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (1 + X + X ^ 2) * S := by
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
  have T : (4 - 12*X^2 - 12*X^3 - 12*X^4 + 20*X^5 + 28*X^6 + 44*X^7 + 24*X^8 + 12*X^9)*derivative ℚ G + (-8 - 8*X + 4*X^2 + 40*X^3 + 20*X^4 + 24*X^5 - 36*X^6 - 24*X^7 - 12*X^8)*G = 12*X^2 + 8*X^3 - 12*X^4 - 56*X^5 - 80*X^6 - 72*X^7 - 52*X^8 - 24*X^9 - 12*X^10 := by
    linear_combination (2 + 2*X - 2*X^2 - 4*X^3 - 10*X^4 - 6*X^5 - 6*X^6)*h2 - (2 - 8*X^2 - 24*X^3 - 18*X^4 - 24*X^5)*hG + (1 + 2*X + 3*X^2 + 2*X^3 + X^4)*S*h1 - (2 + 4*X + 6*X^2 + 4*X^3 + 2*X^4)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : -52*(X^2*derivative ℚ (derivative ℚ G)) - 52*(X*(X^2*derivative ℚ (derivative ℚ G))) + 260*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 260*(X^3*(X^2*derivative ℚ (derivative ℚ G))) - 52*(X^4*(X^2*derivative ℚ (derivative ℚ G))) - 156*(X^5*(X^2*derivative ℚ (derivative ℚ G))) - 676*(X^6*(X^2*derivative ℚ (derivative ℚ G))) - 468*(X^7*(X^2*derivative ℚ (derivative ℚ G))) - 312*(X^8*(X^2*derivative ℚ (derivative ℚ G))) + 384*(X*derivative ℚ G) + 232*(X*(X*derivative ℚ G)) - 1144*(X^2*(X*derivative ℚ G)) - 528*(X^3*(X*derivative ℚ G)) - 80*(X^4*(X*derivative ℚ G)) - 360*(X^5*(X*derivative ℚ G)) + 72*(X^6*(X*derivative ℚ G)) - 432*(X^7*(X*derivative ℚ G)) - 960*(X^8*(X*derivative ℚ G)) - 768*(X*G) - 920*(X^2*G) + 1152*(X^3*G) + 2352*(X^4*G) - 624*(X^5*G) - 504*(X^6*G) + 432*(X^7*G) + 960*(X^8*G) = 840*X^3 + 528*X^4 - 1496*X^5 - 1056*X^6 + 1224*X^7 + 1712*X^8 + 1368*X^9 + 1584*X^10 := by
    refine mul_left_cancel₀ (a := 1 + X + X^2) (fun z => by simpa using congrArg constantCoeff z) ?_
    linear_combination (96*X + 128*X^2)*T + (-13*X^2 - 26*X^3)*T1
  have h := congrArg (coeff (m+11)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
