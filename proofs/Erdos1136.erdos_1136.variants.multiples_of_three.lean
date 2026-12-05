import FormalConjectures.ErdosProblems.«1136»

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  refine ⟨fun a ha b hb k h => absurd (Nat.prime_three.dvd_of_dvd_pow (h ▸ dvd_add ha hb)) (by decide), ?_⟩
  have (n : ℕ) : ({m : ℕ | 3 ∣ m} ∩ Set.Iio n).ncard = ⌈(1/3 : ℝ) * n⌉₊ := by
    simpa [← Rat.ceil_cast (α := ℝ), Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset,
      Nat.modEq_zero_iff_dvd, div_eq_inv_mul, Int.ceil_toNat, Set.inter_def, and_comm] using
      congrArg Int.toNat (Nat.count_modEq_card_eq_ceil n (r := 3) (by decide) 0)
  simpa [Set.HasDensity, Set.partialDensity, this, Function.comp_def] using (tendsto_nat_ceil_mul_div_atTop (a := (1 / 3 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
