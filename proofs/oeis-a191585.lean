import OMAStatements.S_oeis_a191585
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

open OMA.S_oeis_a191585 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191585.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((2 - 11 * X + 12 * X ^ 2 + (2 - 9 * X) * S) * (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3 : ℚ⟦X⟧)⁻¹) = G
  have hG : (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3)*G = 2 - 11 * X + 12 * X ^ 2 + (2 - 9 * X) * S := by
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
  have T : (16 - 248*X + 1360*X^2 - 2748*X^3 - 288*X^4 + 5184*X^5)*derivative ℚ G + (-8 + 32*X + 612*X^2 - 4392*X^3 + 7776*X^4)*G = 8 - 32*X - 108*X^2 + 432*X^3 := by
    linear_combination (4 - 34*X + 72*X^2)*h2 - (-26 + 108*X)*hG + (4 - 36*X + 81*X^2)*S*h1 - (8 - 72*X + 162*X^2)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 8*(X^2*derivative ℚ (derivative ℚ G)) - 56*(X*(X^2*derivative ℚ (derivative ℚ G))) + 60*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 144*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 32*(X*derivative ℚ G) - 320*(X*(X*derivative ℚ G)) + 432*(X^2*(X*derivative ℚ G)) + 1368*(X^3*(X*derivative ℚ G)) - 16*(X*G) - 72*(X^2*G) + 1512*(X^3*G) = 16*X + 72*X^2 := by
    refine mul_left_cancel₀ (a := -2 + 25*X - 104*X^2 + 144*X^3) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-4*X + 12*X^2)*T + (-X^2 + 4*X^3)*T1
  have h := congrArg (coeff (m+3)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
