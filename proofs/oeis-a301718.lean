import OMAStatements.S_oeis_a301718

open OMA.S_oeis_a301718 Filter Topology

private theorem shift (n : ℕ) : shell (n + 6) = shell (n + 1) + 28 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change shell (n + 7) = shell (n + 2) + 28
    rw [shell, ih]
    omega

private theorem bounds (n : ℕ) : 28 * n ≤ 5 * shell n + 5 ∧ 5 * shell n ≤ 28 * n + 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
      obtain ⟨hl, hu⟩ := ih (k + 1) (by omega)
      rw [shift]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a301718.main := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hεn : 1 < ε * (n : ℝ) := by
    rw [div_lt_iff₀ hε] at hN
    have hc : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hN, mul_le_mul_of_nonneg_right hc hε.le]
  have hp : 0 < (n : ℝ) := by
    by_contra h
    have hle : ε * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le (le_of_not_gt h)
    linarith
  let d : ℝ := 28 * (n : ℝ) / 5
  have hd : 0 < d := by dsimp [d]; positivity
  have hdε : 1 < ε * d := by dsimp [d]; nlinarith only [hεn]
  obtain ⟨hl, hu⟩ := bounds n
  have hl' : (28 : ℝ) * n ≤ 5 * (shell n : ℝ) + 5 := by exact_mod_cast hl
  have hu' : (5 : ℝ) * (shell n : ℝ) ≤ 28 * n + 5 := by exact_mod_cast hu
  have herrL : d - 1 ≤ (shell n : ℝ) := by dsimp [d]; linarith
  have herrU : (shell n : ℝ) ≤ d + 1 := by dsimp [d]; linarith
  change dist ((shell n : ℝ) / d) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h : 1 - ε < (shell n : ℝ) / d :=
      (lt_div_iff₀ hd).2 (by nlinarith only [herrL, hdε])
    linarith
  · have h : (shell n : ℝ) / d < 1 + ε :=
      (div_lt_iff₀ hd).2 (by nlinarith only [herrU, hdε])
    linarith