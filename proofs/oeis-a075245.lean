import OMAStatements.S_oeis_a075245

open OMA.S_oeis_a075245 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075245.main) := by
  intro claim
  obtain ⟨x, y, z, ⟨expansion, maximal⟩, predicted⟩ := claim 409 (by decide)
  have hz : 7987770 ≤ z := maximal 105 3906 7987770 (by norm_num [Expansion])
  -- Factoring the expansion equation bounds the middle denominator for either candidate.
  have product : ((4 * x - 409) * y - 409 * x) * ((4 * x - 409) * z - 409 * x) =
      (409 * x) ^ 2 := by
    linear_combination (4 * x - 409) * expansion.2.2.2
  have bound {u v R V U : ℤ} (eq : u * v = R) (hR : 0 < R)
      (hV : 0 < V) (hv : V ≤ v) (hU : 0 ≤ U) (cap : R < U * V) : 0 < u ∧ u < U := by
    refine ⟨pos_of_mul_pos_left (eq.symm ▸ hR) (by omega), ?_⟩
    by_contra! hu
    have := mul_le_mul hu hv hV.le (hU.trans hu)
    omega
  rcases predicted with rfl | ⟨_, rfl⟩
  · norm_num at product
    have := bound (U := 75) (V := 3 * 7987770 - 42127) product
      (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    have lo : 14043 ≤ y := by omega
    have hi : y ≤ 14067 := by omega
    interval_cases y <;> omega
  · norm_num at product
    have := bound (U := 33) (V := 7 * 7987770 - 42536) product
      (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    have lo : 6077 ≤ y := by omega
    have hi : y ≤ 6081 := by omega
    interval_cases y <;> omega
