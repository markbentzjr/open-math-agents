import OMAStatements.S_oeis_a088966

/-! The continued fraction collapses: 1 - 2x/(2x + 2^k x/Q) = 2^k/(2Q + 2^k), so
Q(k) = 1 + x*(2*Q(k+1) + 2^k), which is solved by Q(k) = 1/(1-2x) + 2^k*x/(1-4x). Its coefficients
give a(n+1) = 2^(n+1) + 4^n for all n, but 4374 = 2*3^7 is a term (with m = 35: rad 35 = rad 4375 = 35,
rad 36 = rad 4374 = 6) and is not of that form. -/

open PowerSeries

namespace A088966Aux

open OMA.S_oeis_a088966

noncomputable def G2 : ℚ⟦X⟧ := PowerSeries.mk (fun n => (2 : ℚ) ^ n)
noncomputable def G4 : ℚ⟦X⟧ := PowerSeries.mk (fun n => (4 : ℚ) ^ n)

theorem G2_eq : G2 = 1 + X * (C (2 : ℚ) * G2) := by
  ext n
  rcases n with _ | n
  · simp [G2]
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul, coeff_C_mul]
    simp only [G2, coeff_mk]
    ring

theorem G4_eq : G4 = 1 + X * (C (4 : ℚ) * G4) := by
  ext n
  rcases n with _ | n
  · simp [G4]
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul, coeff_C_mul]
    simp only [G4, coeff_mk]
    ring

noncomputable def Qs (k : ℕ) : ℚ⟦X⟧ := G2 + 2 ^ k * X * G4

theorem cG2 : constantCoeff G2 = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, G2, coeff_mk, pow_zero]

theorem cQ (k : ℕ) : constantCoeff (Qs k) = 1 := by
  simp [Qs, cG2]

theorem Qs_rec (k : ℕ) : Qs k = 1 + X * (2 * Qs (k + 1) + 2 ^ k) := by
  have h2 := G2_eq
  have h4 := G4_eq
  rw [map_ofNat] at h2 h4
  unfold Qs
  linear_combination h2 + (2 ^ k * X) * h4

theorem pf_4374 : Nat.primeFactors 4374 = {2} ∪ {3} := by decide +kernel

theorem pf_36 : Nat.primeFactors 36 = {2} ∪ {3} := by decide +kernel

theorem pf_35 : Nat.primeFactors 35 = {5} ∪ {7} := by decide +kernel

theorem pf_4375 : Nat.primeFactors 4375 = {5} ∪ {7} := by decide +kernel

theorem P4374 : P 4374 := by
  refine ⟨35, by norm_num, by norm_num, ?_, ?_⟩
  · unfold rad
    rw [show (35 + 1 : ℕ) = 36 by norm_num, pf_4374, pf_36]
  · unfold rad
    rw [show (4374 + 1 : ℕ) = 4375 by norm_num, pf_35, pf_4375]

end A088966Aux

open OMA.S_oeis_a088966 A088966Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a088966.main := by
  intro h
  let R : ℕ → ℚ⟦X⟧ := fun k => (Qs (k + 1))⁻¹
  let V : ℕ → ℚ⟦X⟧ := fun k => 2 + 2 ^ k * R k
  let Cc : ℕ → ℚ⟦X⟧ := fun k => 2 * (V k)⁻¹
  let E : ℕ → ℚ⟦X⟧ := fun k => 2 ^ k * X * (1 - Cc k)⁻¹
  have hR : ∀ k, R k * Qs (k + 1) = 1 := fun k =>
    PowerSeries.inv_mul_cancel _ (by rw [cQ]; norm_num)
  have cR : ∀ k, constantCoeff (R k) = 1 := fun k => by
    simp only [R, PowerSeries.constantCoeff_inv, cQ, inv_one]
  have cV : ∀ k, constantCoeff (V k) = 2 + 2 ^ k := fun k => by
    simp only [V, map_add, map_mul, map_pow, map_ofNat, cR, mul_one]
  have hV : ∀ k, (V k)⁻¹ * V k = 1 := fun k =>
    PowerSeries.inv_mul_cancel _ (by rw [cV]; positivity)
  have cC : ∀ k, constantCoeff (1 - Cc k) = 2 ^ k / (2 + 2 ^ k) := fun k => by
    simp only [Cc, map_sub, map_one, map_mul, map_ofNat, PowerSeries.constantCoeff_inv, cV]
    have : (2 : ℚ) + 2 ^ k ≠ 0 := by positivity
    field_simp
    ring
  have hmi : ∀ k, (1 - Cc k) * (1 - Cc k)⁻¹ = 1 := fun k =>
    PowerSeries.mul_inv_cancel _ (by rw [cC]; positivity)
  have hC : ∀ k, Cc k * (2 * X + 2 ^ k * X * R k) = 2 * X := fun k => by
    have e : 2 * X + 2 ^ k * X * R k = X * V k := by simp only [V]; ring
    rw [e]
    simp only [Cc]
    linear_combination (2 * X) * hV k
  have hE : ∀ k, E k * (1 - Cc k) = 2 ^ k * X := fun k => by
    simp only [E]
    linear_combination (2 ^ k * X) * hmi k
  have hW : ∀ k, (1 - Cc k) * (X * (2 * Qs (k + 1) + 2 ^ k)) = 2 ^ k * X := fun k => by
    simp only [Cc]
    have hv := hV k
    simp only [V] at hv ⊢
    linear_combination (-2 * X * Qs (k + 1)) * hv + (2 * 2 ^ k * (2 + 2 ^ k * R k)⁻¹ * X) * hR k
  have hQ : ∀ k, Qs k = 1 + E k := fun k => by
    have hEk : E k = X * (2 * Qs (k + 1) + 2 ^ k) := by
      linear_combination (1 - Cc k)⁻¹ * hE k - (1 - Cc k)⁻¹ * hW k -
        (E k - X * (2 * Qs (k + 1) + 2 ^ k)) * hmi k
    rw [hEk]
    exact Qs_rec k
  have key := h Qs R Cc E hR hC hE hQ
  have hcoef : ∀ n, (a (n + 1) : ℚ) = 2 ^ (n + 1) + 4 ^ n := by
    intro n
    have e := congrArg (coeff (n + 1)) key
    rw [coeff_succ_X_mul, coeff_mk] at e
    rw [e]
    simp only [Qs, pow_zero, one_mul, map_sub, map_add, coeff_one, if_neg (Nat.succ_ne_zero n),
      sub_zero, coeff_succ_X_mul, G2, G4, coeff_mk]
  classical
  have hc := Nat.nth_count P4374
  set c := Nat.count P 4374
  have hac : a (c + 1) = 4374 := by
    simp only [a, Nat.add_sub_cancel]
    exact hc
  have h1 := hcoef c
  rw [hac] at h1
  have h2 : (4374 : ℕ) = 2 ^ (c + 1) + 4 ^ c := by exact_mod_cast h1
  rcases Nat.lt_or_ge c 7 with hlt | hge
  · interval_cases c <;> norm_num at h2
  · have : 16384 ≤ 4 ^ c :=
      calc 16384 = 4 ^ 7 := by norm_num
        _ ≤ 4 ^ c := Nat.pow_le_pow_right (by norm_num) hge
    have h3 : 4 ^ c ≤ 4374 := by
      rw [h2]
      exact Nat.le_add_left _ _
    omega
