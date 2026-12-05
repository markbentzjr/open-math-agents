import OMAReductions.R_oeis_a174341_R1

namespace NumIdentity

theorem gcd_eq (N D m X : ℤ) (hc : IsCoprime N D) (hX : X = N * m + D) :
    Int.gcd (m ^ 2) X = Int.gcd (D * m) X := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have h1 : (Int.gcd (m ^ 2) X : ℤ) ∣ m ^ 2 := Int.gcd_dvd_left _ _
      have h2 : (Int.gcd (m ^ 2) X : ℤ) ∣ X := Int.gcd_dvd_right _ _
      have : D * m = X * m - N * m ^ 2 := by rw [hX]; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h1 _)
    · exact Int.gcd_dvd_right _ _
  · apply Int.dvd_gcd
    · have h1 : (Int.gcd (D * m) X : ℤ) ∣ D * m := Int.gcd_dvd_left _ _
      have h2 : (Int.gcd (D * m) X : ℤ) ∣ X := Int.gcd_dvd_right _ _
      have hN : (Int.gcd (D * m) X : ℤ) ∣ N * m ^ 2 := by
        have : N * m ^ 2 = X * m - D * m := by rw [hX]; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left h2 _) h1
      have hD : (Int.gcd (D * m) X : ℤ) ∣ D * m ^ 2 := by
        have : D * m ^ 2 = (D * m) * m := by ring
        rw [this]
        exact dvd_mul_of_dvd_left h1 _
      obtain ⟨a, b, hab⟩ := hc
      have : m ^ 2 = a * (N * m ^ 2) + b * (D * m ^ 2) := by
        linear_combination (-(m ^ 2)) * hab
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hN _) (dvd_mul_of_dvd_right hD _)
    · exact Int.gcd_dvd_right _ _

theorem key (r : ℚ) (m : ℕ) (hm : 0 < m) :
    ((r.num : ℚ) / (m : ℚ) + (r.den : ℚ) / (m : ℚ) ^ 2).num = (r + 1 / (m : ℚ)).num := by
  set N : ℤ := r.num
  set D : ℤ := (r.den : ℤ)
  set X : ℤ := N * m + D with hX
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hD0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have e1 : (r.num : ℚ) / (m : ℚ) + (r.den : ℚ) / (m : ℚ) ^ 2 = Rat.divInt X ((m : ℤ) ^ 2) := by
    rw [Rat.divInt_eq_div]
    simp only [X, N, D]
    push_cast
    field_simp
  have e2 : r + 1 / (m : ℚ) = Rat.divInt X (D * m) := by
    rw [Rat.divInt_eq_div]
    conv_lhs => rw [← Rat.num_div_den r]
    simp only [X, N, D]
    push_cast
    field_simp
  have hc : IsCoprime N D := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  have hmpos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
  have hDpos : (0 : ℤ) < D * m := by
    have : (0 : ℤ) < D := by simp only [D]; exact_mod_cast r.den_pos
    positivity
  rw [e1, e2, Rat.num_divInt, Rat.num_divInt, Int.sign_eq_one_of_pos hmpos,
    Int.sign_eq_one_of_pos hDpos, gcd_eq N D m X hc hX]

end NumIdentity

theorem OMA.solution : OMA.R_oeis_a174341_R1.H1 := by
  intro n
  unfold OMA.S_oeis_a174341.q OMA.S_oeis_a174341.a
  have h := NumIdentity.key (bernoulli' n) (n + 1) (Nat.succ_pos n)
  push_cast at h
  exact h
