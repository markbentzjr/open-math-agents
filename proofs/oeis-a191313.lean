import OMAStatements.S_oeis_a191313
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

open OMA.S_oeis_a191313 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191313.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X ^ 2 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-1 + 4 * X + X ^ 2 - 16 * X ^ 3 + 12 * X ^ 4 + (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * S) * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6)*G = -1 + 4 * X + X ^ 2 - 16 * X ^ 3 + 12 * X ^ 4 + (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * S := by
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
  have T : (4 - 36*X + 104*X^2 + 8*X^3 - 684*X^4 + 1420*X^5 - 448*X^6 - 2544*X^7 + 4672*X^8 - 3776*X^9 + 1536*X^10 - 256*X^11)*derivative ℚ G + (-4 + 16*X + 72*X^2 - 560*X^3 + 1148*X^4 - 3872*X^6 + 7232*X^7 - 6336*X^8 + 2816*X^9 - 512*X^10)*G = 16*X - 92*X^2 + 128*X^3 + 196*X^4 - 712*X^5 + 688*X^6 - 224*X^7 := by
    linear_combination (2 - 8*X + 2*X^2 + 28*X^3 - 40*X^4 + 16*X^5)*h2 - (-8 + 12*X + 52*X^2 - 120*X^3 + 64*X^4)*hG + (1 - 8*X + 26*X^2 - 44*X^3 + 41*X^4 - 20*X^5 + 4*X^6)*S*h1 - (2 - 16*X + 52*X^2 - 88*X^3 + 82*X^4 - 40*X^5 + 8*X^6)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : 12*(X^2*derivative ℚ (derivative ℚ G)) - 48*(X*(X^2*derivative ℚ (derivative ℚ G))) + 12*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 168*(X^3*(X^2*derivative ℚ (derivative ℚ G))) - 240*(X^4*(X^2*derivative ℚ (derivative ℚ G))) + 96*(X^5*(X^2*derivative ℚ (derivative ℚ G))) - 40*(X*derivative ℚ G) + 88*(X*(X*derivative ℚ G)) + 8*(X^2*(X*derivative ℚ G)) + 184*(X^3*(X*derivative ℚ G)) - 688*(X^4*(X*derivative ℚ G)) + 448*(X^5*(X*derivative ℚ G)) + 40*(X*G) + 40*(X^2*G) - 264*(X^3*G) - 64*(X^4*G) + 320*(X^5*G) = -112*X^2 := by
    refine mul_left_cancel₀ (a := -1 + 6*X - 6*X^2 - 32*X^3 + 87*X^4 - 30*X^5 - 152*X^6 + 240*X^7 - 144*X^8 + 32*X^9) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (10*X - 22*X^2 - 70*X^3 + 100*X^4)*T + (-3*X^2 + 3*X^3 + 12*X^4 - 12*X^5)*T1
  have h := congrArg (coeff (m+5)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
