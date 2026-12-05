import OMAStatements.S_mse_2944333

open OMA.S_mse_2944333

theorem OMA.solution : type_of% @OMA.S_mse_2944333.main := by
  intro k hk
  have h23 : (2 : ℚ) ^ k < 3 ^ k :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hk)
  have h34 : (3 : ℚ) ^ k < 4 ^ k :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hk)
  constructor
  · unfold constantQuotient
    simp only [one_mul]
    apply (div_eq_iff (sub_ne_zero.mpr h23.ne)).mpr
    have hh := geom_sum₂_mul (2 : ℚ) 3 k
    norm_num at hh
    linarith
  · unfold constantQuotient
    simp only [pow_mul, show (2 : ℚ)^2 = 4 by norm_num]
    apply (div_eq_iff (sub_ne_zero.mpr h34.ne.symm)).mpr
    have hh := geom_sum₂_mul (4 : ℚ) 3 k
    norm_num at hh
    linarith