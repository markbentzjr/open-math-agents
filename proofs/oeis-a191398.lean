import OMAStatements.S_oeis_a191398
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

open OMA.S_oeis_a191398 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191398.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X ^ 2 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((1 - X - 2 * X ^ 3 + (-1 + X) * S) * (2 - 6 * X + 4 * X ^ 2 + 2 * X ^ 4 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 6 * X + 4 * X ^ 2 + 2 * X ^ 4)*G = 1 - X - 2 * X ^ 3 + (-1 + X) * S := by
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
  have T : (-4 + 16*X - 4*X^2 - 56*X^3 + 76*X^4 - 28*X^5 + 16*X^6 - 16*X^7)*derivative ℚ G + (8 - 32*X + 40*X^2 - 32*X^3 + 12*X^4 + 48*X^5 - 32*X^6)*G = -8*X + 28*X^2 - 16*X^3 - 32*X^4 + 16*X^5 := by
    linear_combination (-2 + 2*X + 8*X^2 - 8*X^3)*h2 - (2 + 8*X - 16*X^2)*hG + (1 - 2*X + X^2)*S*h1 - (2 - 4*X + 2*X^2)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : -4*(X^2*derivative ℚ (derivative ℚ G)) + 12*(X*(X^2*derivative ℚ (derivative ℚ G))) + 8*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 48*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 28*(X^4*(X^2*derivative ℚ (derivative ℚ G))) + 16*(X^6*(X^2*derivative ℚ (derivative ℚ G))) + 16*(X*derivative ℚ G) - 24*(X*(X*derivative ℚ G)) - 48*(X^2*(X*derivative ℚ G)) + 48*(X^3*(X*derivative ℚ G)) + 16*(X^4*(X*derivative ℚ G)) + 80*(X^6*(X*derivative ℚ G)) - 32*(X*G) + 64*(X^2*G) - 16*(X^3*G) + 16*(X^4*G) + 16*(X^5*G) + 64*(X^6*G) = 24*X^2 - 32*X^3 - 16*X^4 - 16*X^5 := by
    refine mul_left_cancel₀ (a := -1 + X) (fun z => by simpa using congrArg constantCoeff z) ?_
    linear_combination (4*X)*T + (-X^2)*T1
  have h := congrArg (coeff (m+8)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
