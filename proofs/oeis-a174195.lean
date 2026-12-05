import OMAStatements.S_oeis_a174195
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

open OMA.S_oeis_a174195 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a174195.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1/2:ℚ)^2 = 1+X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S^2 = 1 - 4 * X := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((X ^ 2 - 7 * X ^ 3 + 4 * X ^ 4 + 49 * X ^ 5 - 72 * X ^ 6 + 16 * X ^ 7 + (-X ^ 2 + 5 * X ^ 3 + 6 * X ^ 4 - 45 * X ^ 5 + 24 * X ^ 6) * S) * (2 - 16 * X + 32 * X ^ 2 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 16 * X + 32 * X ^ 2)*G = X ^ 2 - 7 * X ^ 3 + 4 * X ^ 4 + 49 * X ^ 5 - 72 * X ^ 6 + 16 * X ^ 7 + (-X ^ 2 + 5 * X ^ 3 + 6 * X ^ 4 - 45 * X ^ 5 + 24 * X ^ 6) * S := by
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
  have T : (-4*X^2 + 68*X^3 - 408*X^4 + 748*X^5 + 2128*X^6 - 11328*X^7 + 16128*X^8 - 6144*X^9)*derivative ℚ G + (8*X - 132*X^2 + 696*X^3 - 140*X^4 - 11832*X^5 + 44736*X^6 - 63360*X^7 + 27648*X^8)*G = -8*X^5 + 128*X^6 - 760*X^7 + 1940*X^8 - 1736*X^9 + 748*X^10 - 3648*X^11 + 2496*X^12 - 1536*X^13 := by
    linear_combination (-2*X^2 + 18*X^3 - 28*X^4 - 138*X^5 + 408*X^6 - 192*X^7)*h2 - (-4*X + 50*X^2 - 92*X^3 - 666*X^4 + 2268*X^5 - 1248*X^6)*hG + (X^4 - 10*X^5 + 13*X^6 + 150*X^7 - 462*X^8 - 300*X^9 + 2313*X^10 - 2160*X^11 + 576*X^12)*S*h1 - (2*X^4 - 20*X^5 + 26*X^6 + 300*X^7 - 924*X^8 - 600*X^9 + 4626*X^10 - 4320*X^11 + 1152*X^12)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have T2 := congrArg (derivative ℚ) T1
  simp [e, Derivation.leibniz] at T2
  simp only [map_ofNat] at T2
  have key : 16104*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G))) + 16104*(X*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 322080*(X^2*(X^3*derivative ℚ (derivative ℚ (derivative ℚ G)))) - 196208*(X^2*derivative ℚ (derivative ℚ G)) - 608724*(X*(X^2*derivative ℚ (derivative ℚ G))) + 3545120*(X^2*(X^2*derivative ℚ (derivative ℚ G))) + 1120192*(X*derivative ℚ G) + 3006296*(X*(X*derivative ℚ G)) - 15926504*(X^2*(X*derivative ℚ G)) - 1847968*G - 5227128*(X*G) + 28515528*(X^2*G) = 664800*X^4 + 674936*X^5 + 55992*X^6 + 230304*X^7 := by
    refine mul_left_cancel₀ (a := X*(1 - 26*X + 269*X^2 - 1274*X^3 + 1202*X^4 + 15604*X^5 - 72311*X^6 + 88704*X^7 + 215712*X^8 - 885504*X^9 + 1200384*X^10 - 700416*X^11 + 147456*X^12)) (mul_ne_zero X_ne_zero (fun z => by simpa [e] using congrArg constantCoeff z)) ?_
    linear_combination (-288100 + 2845042*X + 3555402*X^2 - 110571148*X^3 + 236084758*X^4 + 692954064*X^5 - 2421264192*X^6 + 1234701696*X^7)*T + (57104*X - 494613*X^2 - 1194763*X^3 + 20525064*X^4 - 34511977*X^5 - 132250320*X^6 + 393393072*X^7 - 189436800*X^8)*T1 + (-4026*X^2 + 32208*X^3 + 60390*X^4 - 1058838*X^5 + 1670790*X^6 + 5990688*X^7 - 16812576*X^8 + 7729920*X^9)*T2
  have h := congrArg (coeff (m+8)) key
  simp [e, coeff_C_mul, t, t2, t3, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
