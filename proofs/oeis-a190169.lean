import OMAStatements.S_oeis_a190169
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

open OMA.S_oeis_a190169 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190169.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6 + (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6)*G = -1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6 + (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S := by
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
  have T : (4 - 28*X + 72*X^2 - 108*X^3 + 172*X^4 - 248*X^5 + 268*X^6 - 300*X^7 + 268*X^8 - 248*X^9 + 172*X^10 - 108*X^11 + 72*X^12 - 28*X^13 + 4*X^14)*derivative ℚ G + (-32*X^3 + 64*X^4 + 64*X^5 - 64*X^7 - 64*X^8 + 32*X^9)*G = 16*X^3 - 32*X^4 - 32*X^5 + 32*X^7 + 32*X^8 - 16*X^9 := by
    linear_combination (2 - 8*X + 8*X^2 - 8*X^3 + 18*X^4 - 8*X^5 + 8*X^6 - 8*X^7 + 2*X^8)*h2 - (-6 + 14*X - 20*X^2 + 54*X^3 - 28*X^4 + 34*X^5 - 42*X^6 + 12*X^7)*hG + (1 - 4*X + 6*X^2 - 8*X^3 + 11*X^4 - 8*X^5 + 6*X^6 - 4*X^7 + X^8)*S*h1 - (2 - 8*X + 12*X^2 - 16*X^3 + 22*X^4 - 16*X^5 + 12*X^6 - 8*X^7 + 2*X^8)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : -4*(X^2*derivative ℚ (derivative ℚ G)) - 4*(X*(X^2*derivative ℚ (derivative ℚ G))) + 56*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 68*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 72*(X^4*(X^2*derivative ℚ (derivative ℚ G))) - 68*(X^5*(X^2*derivative ℚ (derivative ℚ G))) + 76*(X^6*(X^2*derivative ℚ (derivative ℚ G))) - 64*(X^7*(X^2*derivative ℚ (derivative ℚ G))) + 16*(X^8*(X^2*derivative ℚ (derivative ℚ G))) + 4*(X*derivative ℚ G) + 72*(X*(X*derivative ℚ G)) - 208*(X^2*(X*derivative ℚ G)) + 184*(X^3*(X*derivative ℚ G)) - 8*(X^4*(X*derivative ℚ G)) + 220*(X^6*(X*derivative ℚ G)) - 280*(X^7*(X*derivative ℚ G)) + 88*(X^8*(X*derivative ℚ G)) + 64*(X^4*G) = -32*X^4 := by
    refine mul_left_cancel₀ (a := 1 - 6*X + 11*X^2 - 10*X^3 + 22*X^4 - 30*X^5 + 15*X^6 - 30*X^7 + 22*X^8 - 10*X^9 + 11*X^10 - 6*X^11 + X^12) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (X + 12*X^2 - 61*X^3 + 12*X^4 - 25*X^5 + 92*X^6 - 34*X^7)*T + (-X^2 - 2*X^3 + 13*X^4 - 2*X^5 + 3*X^6 - 12*X^7 + 4*X^8)*T1
  have h := congrArg (coeff (m+9)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
