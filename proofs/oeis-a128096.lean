import OMAStatements.S_oeis_a128096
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

open OMA.S_oeis_a128096 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a128096.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5 + (-2 + 3 * X - X ^ 2 + X ^ 3) * S) * (2 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2)*G = 2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5 + (-2 + 3 * X - X ^ 2 + X ^ 3) * S := by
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
  have T : (-8 + 28*X - 20*X^2 + 16*X^3 - 36*X^4 + 16*X^5 - 12*X^6 + 4*X^7)*derivative ℚ G + (-20 + 36*X - 32*X^2 + 92*X^3 - 48*X^4 + 52*X^5 - 20*X^6)*G = -40*X^4 + 24*X^5 - 48*X^6 - 8*X^7 + 24*X^8 := by
    linear_combination (-4 + 14*X - 10*X^2 + 8*X^3 - 18*X^4 + 8*X^5 - 6*X^6 + 2*X^7)*h2 - (10 - 18*X + 16*X^2 - 46*X^3 + 24*X^4 - 26*X^5 + 10*X^6)*hG + (4 - 12*X + 13*X^2 - 10*X^3 + 7*X^4 - 2*X^5 + X^6)*S*h1 - (8 - 24*X + 26*X^2 - 20*X^3 + 14*X^4 - 4*X^5 + 2*X^6)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : -8704*(X^2*derivative ℚ (derivative ℚ G)) + 26464*(X*(X^2*derivative ℚ (derivative ℚ G))) - 9408*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 8352*(X^3*(X^2*derivative ℚ (derivative ℚ G))) - 26816*(X^4*(X^2*derivative ℚ (derivative ℚ G))) + 9056*(X^5*(X^2*derivative ℚ (derivative ℚ G))) + 60040*(X*derivative ℚ G) - 181764*(X*(X*derivative ℚ G)) + 80384*(X^2*(X*derivative ℚ G)) - 32636*(X^3*(X*derivative ℚ G)) + 156240*(X^4*(X*derivative ℚ G)) - 52276*(X^5*(X*derivative ℚ G)) + 150100*(X*G) - 181832*(X^2*G) + 98724*(X^3*G) - 285224*(X^4*G) + 80260*(X^5*G) = 126120*X^5 - 31200*X^6 + 12360*X^7 := by
    refine mul_left_cancel₀ (a := -2 + 3*X - X^2 + X^3) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (15010*X - 17597*X^2)*T + (-2176*X^2 + 2264*X^3)*T1
  have h := congrArg (coeff (m+10)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
