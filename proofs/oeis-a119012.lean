import OMAStatements.S_oeis_a119012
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

open OMA.S_oeis_a119012 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a119012.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S) * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)⁻¹) = G
  have hG : (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3)*G = -1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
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
  have T : (16 - 160*X + 436*X^2 + 68*X^3 - 984*X^4 - 508*X^5 + 96*X^6 + 64*X^7)*derivative ℚ G + (32 - 248*X + 316*X^2 + 792*X^3 - 436*X^4 - 424*X^5 - 32*X^6)*G = 80*X^4 - 288*X^5 - 132*X^6 + 16*X^7 := by
    linear_combination (2 - 14*X + 20*X^2 + 18*X^3 - 8*X^4)*h2 - (-10 + 28*X + 46*X^2 - 28*X^3)*hG + (1 - 6*X + 5*X^2 + 14*X^3 - 2*X^4 - 4*X^5 + X^6)*S*h1 - (2 - 12*X + 10*X^2 + 28*X^3 - 4*X^4 - 8*X^5 + 2*X^6)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have T2 := congrArg (derivative ℚ) T1
  simp [e, Derivation.leibniz] at T2
  simp only [map_ofNat] at T2
  have key : 24*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G))) - 84*(X*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 48*(X^2*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 112*(X^2*derivative ℚ (derivative ℚ G)) + 200*(X*(X^2*derivative ℚ (derivative ℚ G))) - 88*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 160*(X*derivative ℚ G) - 336*(X*(X*derivative ℚ G)) + 8*(X^2*(X*derivative ℚ G)) + 320*(X*G) - 8*(X^2*G) = 0 := by
    refine mul_left_cancel₀ (a := -8 + 132*X - 790*X^2 + 1791*X^3 + 412*X^4 - 6161*X^5 + 754*X^6 + 9238*X^7 + 3766*X^8 - 1737*X^9 - 980*X^10 + 80*X^11 + 64*X^12) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-80*X + 1136*X^2 - 4478*X^3 - 256*X^4 + 16896*X^5 + 10508*X^6 - 2220*X^7 - 1904*X^8)*T + (56*X^2 - 680*X^3 + 2180*X^4 + 391*X^5 - 6396*X^6 - 3683*X^7 + 768*X^8 + 560*X^9)*T1 + (-12*X^3 + 120*X^4 - 327*X^5 - 51*X^6 + 738*X^7 + 381*X^8 - 72*X^9 - 48*X^10)*T2
  have h := congrArg (coeff (m+5)) key
  simp [e, coeff_C_mul, t, t2, t3, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
