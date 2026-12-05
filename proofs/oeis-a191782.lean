import OMAStatements.S_oeis_a191782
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

open OMA.S_oeis_a191782 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191782.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X ^ 2 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7 + (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) * S) * (2 - 6 * X + 4 * X ^ 2 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 6 * X + 4 * X ^ 2)*G = -X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7 + (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) * S := by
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
  have T : (4*X^3 - 16*X^4 + 72*X^6 - 84*X^7 - 24*X^8 + 80*X^9 - 32*X^10)*derivative ℚ G + (-12*X^2 + 40*X^3 + 40*X^4 - 280*X^5 + 244*X^6 + 224*X^7 - 416*X^8 + 160*X^9)*G = 16*X^9 - 12*X^10 - 80*X^11 + 84*X^12 - 8*X^13 := by
    linear_combination (2*X^3 - 2*X^4 - 10*X^5 + 10*X^6 + 8*X^7 - 8*X^8)*h2 - (6*X^2 - 8*X^3 - 42*X^4 + 52*X^5 + 48*X^6 - 56*X^7)*hG + (X^6 - 2*X^7 - X^8 + 4*X^9 - X^10 - 2*X^11 + X^12)*S*h1 - (2*X^6 - 4*X^7 - 2*X^8 + 8*X^9 - 2*X^10 - 4*X^11 + 2*X^12)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : -24*(X^2*derivative ℚ (derivative ℚ G)) + 48*(X*(X^2*derivative ℚ (derivative ℚ G))) + 72*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 192*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 96*(X^4*(X^2*derivative ℚ (derivative ℚ G))) + 260*(X*derivative ℚ G) - 448*(X*(X*derivative ℚ G)) - 708*(X^2*(X*derivative ℚ G)) + 1648*(X^3*(X*derivative ℚ G)) - 752*(X^4*(X*derivative ℚ G)) - 636*G + 824*(X*G) + 2292*(X^2*G) - 4392*(X^3*G) + 1840*(X^4*G) = 176*X^7 + 4*X^8 := by
    refine mul_left_cancel₀ (a := X^2*(1 - 5*X + 7*X^2 + X^3 - 8*X^4 + 4*X^5)) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun z => by simpa [e] using congrArg constantCoeff z)) ?_
    linear_combination (65 - 213*X + 154*X^2)*T + (-6*X + 18*X^2 - 12*X^3)*T1
  have h := congrArg (coeff (m+11)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
