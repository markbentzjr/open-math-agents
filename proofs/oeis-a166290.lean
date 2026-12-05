import OMAStatements.S_oeis_a166290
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

open OMA.S_oeis_a166290 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a166290.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6 + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4)*G = -2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6 + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S := by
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
  have T : (8 - 44*X + 56*X^2 + 108*X^4 - 164*X^5 - 64*X^6 - 144*X^7 + 84*X^8 + 4*X^9 + 32*X^10 - 24*X^11 + 4*X^12)*derivative ℚ G + (4 - 12*X - 20*X^2 + 8*X^3 + 100*X^4 + 84*X^5 + 108*X^6 - 72*X^7 + 4*X^8 - 60*X^9 + 44*X^10 - 8*X^11)*G = 32*X^3 - 52*X^4 - 4*X^5 - 212*X^6 + 32*X^7 - 88*X^8 + 112*X^9 - 52*X^10 + 20*X^11 - 4*X^12 := by
    linear_combination (4 - 14*X + 4*X^2 + 2*X^3 + 30*X^4 + 2*X^5 + 2*X^6 - 8*X^7 + 2*X^8)*h2 - (-10 + 6*X + 8*X^2 + 86*X^3 + 8*X^4 + 10*X^5 - 42*X^6 + 12*X^7)*hG + (4 - 12*X + X^2 + 4*X^3 + 20*X^4 + 2*X^5 - 4*X^7 + X^8)*S*h1 - (8 - 24*X + 2*X^2 + 8*X^3 + 40*X^4 + 4*X^5 - 8*X^7 + 2*X^8)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : -241132*(X^2*derivative ℚ (derivative ℚ G)) - 241132*(X*(X^2*derivative ℚ (derivative ℚ G))) + 2354840*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 128172*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 538744*(X^4*(X^2*derivative ℚ (derivative ℚ G))) - 2057228*(X^5*(X^2*derivative ℚ (derivative ℚ G))) + 666916*(X^6*(X^2*derivative ℚ (derivative ℚ G))) + 1517352*(X*derivative ℚ G) + 188772*(X*(X*derivative ℚ G)) - 9077828*(X^2*(X*derivative ℚ G)) + 7712644*(X^3*(X*derivative ℚ G)) + 5034116*(X^4*(X*derivative ℚ G)) + 3065260*(X^5*(X*derivative ℚ G)) - 1452404*(X^6*(X*derivative ℚ G)) + 758676*(X*G) + 1749944*(X^2*G) - 3336964*(X^3*G) - 6836000*(X^4*G) - 1897492*(X^5*G) + 1570976*(X^6*G) = 3175824*X^4 + 6912540*X^5 + 1167768*X^6 + 118572*X^7 := by
    refine mul_left_cancel₀ (a := 2 - 11*X + 14*X^2 + 27*X^4 - 41*X^5 - 16*X^6 - 36*X^7 + 21*X^8 + X^9 + 8*X^10 - 6*X^11 + X^12) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (379338*X - 254222*X^2 - 3475117*X^3 + 953316*X^4 - 17731*X^5 + 5075740*X^6 - 2030391*X^7)*T + (-60283*X^2 - 60283*X^3 + 588710*X^4 - 32043*X^5 + 134686*X^6 - 514307*X^7 + 166729*X^8)*T1
  have h := congrArg (coeff (m+8)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
