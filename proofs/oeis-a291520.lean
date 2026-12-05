import OMAStatements.S_oeis_a291520

open PowerSeries OMA.S_oeis_a291520

private theorem ceil_div_eq_one (h d : ℕ) (hh : 0 < h) (hd : h ≤ d) :
    ⌈(h : ℚ) / d⌉ = 1 := by
  have pos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  refine Int.ceil_eq_iff.mpr ⟨?_, (div_le_one pos).mpr (by exact_mod_cast hd)⟩
  norm_num
  positivity

private theorem val_large (n d : ℕ) (hn : 5 ≤ n) (hd : 4 < d) :
    val n 4 2 d = 5 := by
  unfold val
  rw [ceil_div_eq_one 4 d (by decide) (by omega), ceil_div_eq_one 2 d (by decide) (by omega)]
  norm_num [delta, min_def]
  split_ifs <;> omega

private theorem a_large (n : ℕ) (hn : 5 ≤ n) : a n = if 2 ∣ n then 4 else 5 := by
  unfold a uhat
  apply le_antisymm
  · apply (Finset.fold_min_le _).mpr
    split_ifs with even
    · refine Or.inr ⟨2, Nat.mem_divisors.mpr ⟨even, by omega⟩, ?_⟩
      norm_num [val, delta, min_def]
      omega
    · exact Or.inr ⟨n, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩,
        (val_large n n hn (by omega)).le⟩
  · refine (Finset.le_fold_min _).mpr ⟨by split_ifs <;> omega, ?_⟩
    intro d hd
    have dvd := (Nat.mem_divisors.mp hd).1
    have pos := Nat.pos_of_dvd_of_pos dvd (show 0 < n by omega)
    by_cases h : 4 < d
    · rw [val_large n d hn h]
      split_ifs <;> decide
    · interval_cases d <;> norm_num [val, delta, min_def] <;> split_ifs <;> omega

private theorem a_small (n : ℕ) (hn : n < 5) : a n = n := by
  interval_cases n <;> decide +kernel

private theorem periodic (n : ℕ) (hn : 5 < n) : a n = a (n - 2) := by
  by_cases h : 7 ≤ n
  · rw [a_large n (by omega), a_large (n - 2) (by omega)]
    simp only [show (2 ∣ n) ↔ 2 ∣ n - 2 by omega]
  · obtain rfl : n = 6 := by omega
    decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a291520.main := by
  refine ⟨periodic, ?_⟩
  have coefficients : (fun n => if n = 0 then (0 : ℤ) else a n) = a := by
    funext n
    by_cases hn : n = 0 <;> simp [hn, a_small]
  rw [coefficients, mul_sub, mul_one,
    show (X * (-2 * X^4 - 2 * X^3 - 2 * X^2 - 2 * X - 1) : ℤ⟦X⟧) =
      -X - C 2 * (X^2 + X^3 + X^4 + X^5) by simp; ring]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_X, coeff_X_pow,
    coeff_mul_X_pow', coeff_mk]
  -- Beyond the numerator's degree, the recurrence cancels the two coefficients.
  by_cases h : n ≤ 5
  · interval_cases n <;> norm_num [a_small, a_large]
  · rw [if_pos (by omega), periodic n (by omega), sub_self]
    split_ifs <;> omega
