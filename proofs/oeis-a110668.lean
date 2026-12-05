import OMAStatements.S_oeis_a110668

namespace OMA.S_oeis_a110668

theorem rec4 (n : ℕ) :
    a0 (n + 4) - 2 * a0 (n + 3) + 3 * a0 (n + 2) - 2 * a0 (n + 1) + a0 n = 0 := by
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr
  · have h0 : n % 6 = 0 := hr
    have h1 : (n + 1) % 6 = 1 := by omega
    have h2 : (n + 2) % 6 = 2 := by omega
    have h3 : (n + 3) % 6 = 3 := by omega
    have h4 : (n + 4) % 6 = 4 := by omega
    simp [a0, per, h0, h1, h2, h3, h4]
    ring
  · have h0 : n % 6 = 1 := hr
    have h1 : (n + 1) % 6 = 2 := by omega
    have h2 : (n + 2) % 6 = 3 := by omega
    have h3 : (n + 3) % 6 = 4 := by omega
    have h4 : (n + 4) % 6 = 5 := by omega
    simp [a0, per, h0, h1, h2, h3, h4]
    ring
  · have h0 : n % 6 = 2 := hr
    have h1 : (n + 1) % 6 = 3 := by omega
    have h2 : (n + 2) % 6 = 4 := by omega
    have h3 : (n + 3) % 6 = 5 := by omega
    have h4 : (n + 4) % 6 = 0 := by omega
    simp [a0, per, h0, h1, h2, h3, h4]
    ring
  · have h0 : n % 6 = 3 := hr
    have h1 : (n + 1) % 6 = 4 := by omega
    have h2 : (n + 2) % 6 = 5 := by omega
    have h3 : (n + 3) % 6 = 0 := by omega
    have h4 : (n + 4) % 6 = 1 := by omega
    simp [a0, per, h0, h1, h2, h3, h4]
    ring
  · have h0 : n % 6 = 4 := hr
    have h1 : (n + 1) % 6 = 5 := by omega
    have h2 : (n + 2) % 6 = 0 := by omega
    have h3 : (n + 3) % 6 = 1 := by omega
    have h4 : (n + 4) % 6 = 2 := by omega
    simp [a0, per, h0, h1, h2, h3, h4]
    ring
  · have h0 : n % 6 = 5 := hr
    have h1 : (n + 1) % 6 = 0 := by omega
    have h2 : (n + 2) % 6 = 1 := by omega
    have h3 : (n + 3) % 6 = 2 := by omega
    have h4 : (n + 4) % 6 = 3 := by omega
    simp [a0, per, h0, h1, h2, h3, h4]
    ring

theorem arr_zero (m : ℕ) : arr m 0 = 0 := by
  cases m <;> simp [arr, a0]

theorem arr_succ (m n : ℕ) : arr (m + 1) (n + 1) = arr m (n + 1) + arr (m + 1) n := by
  rw [arr]

noncomputable def F (m : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (arr m n : ℚ)

theorem F_succ (m : ℕ) : F (m + 1) * (1 - PowerSeries.X) = F m := by
  ext n
  rcases n with _ | n
  · simp [F, arr_zero]
  · rw [mul_sub, mul_one]
    simp only [map_sub, F, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X]
    rw [arr_succ]
    push_cast
    ring

theorem coeffF0 (m : ℕ) : PowerSeries.coeff m (F 0) = (a0 m : ℚ) := by
  simp [F, arr]

theorem F0 : F 0 * (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ 2 = PowerSeries.X - 2 * PowerSeries.X ^ 2 := by
  have h2 : (PowerSeries.C (2 : ℚ)) = 2 := map_ofNat _ 2
  have h3 : (PowerSeries.C (3 : ℚ)) = 3 := map_ofNat _ 3
  have hL : F 0 * (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ 2
      = F 0 - PowerSeries.C 2 * (F 0 * PowerSeries.X ^ 1) + PowerSeries.C 3 * (F 0 * PowerSeries.X ^ 2)
        - PowerSeries.C 2 * (F 0 * PowerSeries.X ^ 3) + F 0 * PowerSeries.X ^ 4 := by
    rw [h2, h3]; ring
  have hR : (PowerSeries.X - 2 * PowerSeries.X ^ 2 : PowerSeries ℚ) =
      PowerSeries.X ^ 1 - PowerSeries.C 2 * PowerSeries.X ^ 2 := by
    rw [h2]; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, coeffF0]
  rcases n with _ | _ | _ | _ | n
  · simp [a0]
  · simp [a0, per]
  · simp [a0, per]
  · simp [a0, per]
  · have h := rec4 n
    have e1 : n + 1 + 1 + 1 + 1 - 1 = n + 3 := by omega
    have e2 : n + 1 + 1 + 1 + 1 - 2 = n + 2 := by omega
    have e3 : n + 1 + 1 + 1 + 1 - 3 = n + 1 := by omega
    have e4 : n + 1 + 1 + 1 + 1 - 4 = n := by omega
    simp only [e1, e2, e3, e4, if_true, show ¬ (n + 1 + 1 + 1 + 1 < 4) from by omega]
    have h' : ((a0 (n + 4) - 2 * a0 (n + 3) + 3 * a0 (n + 2) - 2 * a0 (n + 1) + a0 n : ℤ) : ℚ) = 0 := by
      rw [h]; simp
    push_cast at h'
    simp
    linarith

end OMA.S_oeis_a110668

open OMA.S_oeis_a110668 in
theorem OMA.solution : type_of% @OMA.S_oeis_a110668.main := by
  have h3 : F 3 * (1 - PowerSeries.X) ^ 3 = F 0 := by
    have e : (1 - PowerSeries.X : PowerSeries ℚ) ^ 3 =
        (1 - PowerSeries.X) * (1 - PowerSeries.X) * (1 - PowerSeries.X) := by ring
    rw [e, ← mul_assoc, ← mul_assoc, F_succ, F_succ, F_succ]
  have hd : (((PowerSeries.X : PowerSeries ℚ) ^ 2 - PowerSeries.X + 1) ^ 2 *
      (PowerSeries.X - 1) ^ 3) = -((1 - PowerSeries.X) ^ 3 *
        (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ 2) := by ring
  have hG : G = F 3 := rfl
  rw [hd, hG]
  calc F 3 * -((1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ 2)
      = -((F 3 * (1 - PowerSeries.X) ^ 3) * (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ 2) := by ring
    _ = -(F 0 * (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ 2) := by rw [h3]
    _ = _ := by rw [F0]; ring
