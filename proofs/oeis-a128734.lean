import OMAStatements.S_oeis_a128734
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

open OMA.S_oeis_a128734 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a128734.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 6 * X + 5 * X ^ 2 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-2 * X + 17 * X ^ 2 - 40 * X ^ 3 + 26 * X ^ 4 - 5 * X ^ 5 + (2 * X - 11 * X ^ 2 + 11 * X ^ 3 - 3 * X ^ 4) * S) * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3 : ℚ⟦X⟧)⁻¹) = G
  have hG : (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3)*G = -2 * X + 17 * X ^ 2 - 40 * X ^ 3 + 26 * X ^ 4 - 5 * X ^ 5 + (2 * X - 11 * X ^ 2 + 11 * X ^ 3 - 3 * X ^ 4) * S := by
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
  have T : (32*X - 560*X^2 + 3768*X^3 - 12308*X^4 + 20840*X^5 - 19404*X^6 + 10052*X^7 - 2720*X^8 + 300*X^9)*derivative ℚ G + (-32 + 640*X - 4952*X^2 + 18520*X^3 - 35196*X^4 + 35668*X^5 - 19500*X^6 + 5420*X^7 - 600*X^8)*G = 128*X^5 - 880*X^6 + 1344*X^7 - 748*X^8 + 140*X^9 := by
    linear_combination (4*X - 46*X^2 + 174*X^3 - 248*X^4 + 146*X^5 - 30*X^6)*h2 - (4 - 80*X + 436*X^2 - 816*X^3 + 602*X^4 - 150*X^5)*hG + (4*X^2 - 44*X^3 + 165*X^4 - 254*X^5 + 187*X^6 - 66*X^7 + 9*X^8)*S*h1 - (8*X^2 - 88*X^3 + 330*X^4 - 508*X^5 + 374*X^6 - 132*X^7 + 18*X^8)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have T2 := congrArg (derivative ℚ) T1
  simp [e, Derivation.leibniz] at T2
  simp only [map_ofNat] at T2
  have key : 24*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G))) - 156*(X*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) + 192*(X^2*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 60*(X^3*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 280*(X^2*derivative ℚ (derivative ℚ G)) + 1448*(X*(X^2*derivative ℚ (derivative ℚ G))) - 1376*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 280*(X^3*(X^2*derivative ℚ (derivative ℚ G))) + 1040*(X*derivative ℚ G) - 4560*(X*(X*derivative ℚ G)) + 3776*(X^2*(X*derivative ℚ G)) - 560*(X^3*(X*derivative ℚ G)) - 1040*G + 5760*(X*G) - 4800*(X^2*G) + 560*(X^3*G) = 0 := by
    refine mul_left_cancel₀ (a := -16 + 432*X - 4920*X^2 + 30720*X^3 - 114729*X^4 + 264201*X^5 - 379152*X^6 + 343482*X^7 - 196314*X^8 + 68660*X^9 - 13425*X^10 + 1125*X^11) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (-520 + 9560*X - 64440*X^2 + 190538*X^3 - 238045*X^4 + 129615*X^5 - 25650*X^6)*T + (152*X - 2636*X^2 + 16598*X^3 - 45535*X^4 + 52228*X^5 - 25945*X^6 + 4650*X^7)*T1 + (-12*X^2 + 192*X^3 - 1119*X^4 + 2841*X^5 - 2994*X^6 + 1365*X^7 - 225*X^8)*T2
  have h := congrArg (coeff (m+5)) key
  simp [e, coeff_C_mul, t, t2, t3, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
