import OMAStatements.S_mse_4447984

namespace OMA.P4447984

lemma binom (a n : ℕ) : ∃ N : ℕ, (1 + a) ^ n = 1 + n * a + a ^ 2 * N := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + n + a * N, ?_⟩
    rw [pow_succ (1 + a) n, hN]
    ring

lemma four_pow (s : ℕ) : (4 : ℝ) ^ (s + 1) = 4 * ((2 : ℝ) ^ s) ^ 2 := by
  have h : ((2 : ℝ) ^ s) ^ 2 = 4 ^ s := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [pow_succ (4 : ℝ) s, h]
  ring

lemma value (s t : ℕ) : ∃ N : ℕ,
    (((2 ^ s * t : ℕ) : ℝ) + 1 / 2) ^ (2 * (s + 1)) =
      1 / 4 ^ (s + 1) + ((s : ℝ) + 1) / 2 ^ s * t + N := by
  obtain ⟨N, hN⟩ := binom (2 ^ (s + 1) * t) (2 * (s + 1))
  refine ⟨t ^ 2 * N, ?_⟩
  have hN2 : ((1 : ℝ) + 2 ^ (s + 1) * t) ^ (2 * (s + 1)) =
      1 + ((2 * (s + 1) : ℕ) : ℝ) * (2 ^ (s + 1) * t) + (2 ^ (s + 1) * t) ^ 2 * N := by
    exact_mod_cast hN
  have h2 : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  have e1 : (((2 ^ s * t : ℕ) : ℝ) + 1 / 2) = (1 + 2 ^ (s + 1) * t) / 2 := by
    push_cast
    ring
  have e2 : (2 : ℝ) ^ (2 * (s + 1)) = 4 ^ (s + 1) := by
    rw [pow_mul]
    norm_num
  rw [e1, div_pow, hN2, e2, four_pow]
  push_cast
  field_simp
  ring

end OMA.P4447984

open OMA.S_mse_4447984 OMA.P4447984 in
theorem OMA.solution : type_of% @OMA.S_mse_4447984.main := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ε 1 / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hη0 : 0 < η := by
    rw [hηdef]
    linarith
  have hηε : η < ε := by
    rw [hηdef]
    have h := min_le_left ε 1
    linarith
  have hη1 : η ≤ 1 / 2 := by
    rw [hηdef]
    have h := min_le_right ε 1
    linarith
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, (s : ℝ) / 2 ^ s < η / 3 ∧ (1 / 2 : ℝ) ^ s < η / 3 := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h3 : (0 : ℝ) < η / 3 := by linarith
    have e1 := h1.eventually (gt_mem_nhds h3)
    have e2 := h2.eventually (gt_mem_nhds h3)
    obtain ⟨s, a, b⟩ := (e1.and e2).exists
    refine ⟨s, ?_, b⟩
    simpa using a
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ((s : ℝ) + 1) / 2 ^ s := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / 4 ^ (s + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    positivity
  have hc0 : 0 < c := by
    rw [hcdef]
    positivity
  have hd : δ = (s : ℝ) / 2 ^ s + (1 / 2) ^ s := by
    rw [hδdef, one_div, inv_pow, add_div, one_div]
  have hcc : c ≤ (1 / 2 : ℝ) ^ s := by
    rw [hcdef, one_div, one_div, inv_pow]
    apply inv_anti₀ (by positivity)
    calc (2 : ℝ) ^ s ≤ 4 ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
      _ ≤ 4 ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)
  have hδc : δ + c < η := by linarith
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = max (x - η) 0 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hudef]
    exact le_max_right _ _
  have hu1 : x - η ≤ u := by
    rw [hudef]
    exact le_max_left _ _
  have hu2 : u ≤ 1 - η := by
    rw [hudef]
    exact max_le (by linarith [hx.2]) (by linarith)
  have hu4 : u ≤ x := by
    rw [hudef]
    exact max_le (by linarith) hx.1
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = ⌊u / δ⌋₊ + 1 := ⟨_, rfl⟩
  have htpos : 0 < t := by
    rw [htdef]
    exact Nat.succ_pos _
  have ht1 : u / δ < t := by
    rw [htdef]
    push_cast
    exact Nat.lt_floor_add_one _
  have ht2 : (t : ℝ) ≤ u / δ + 1 := by
    rw [htdef]
    push_cast
    have h := Nat.floor_le (div_nonneg hu0 hδ0.le)
    linarith
  have hm1 : u < δ * t := by
    have h := mul_lt_mul_of_pos_left ht1 hδ0
    rw [mul_div_cancel₀ _ hδ0.ne'] at h
    exact h
  have hm2 : δ * t ≤ u + δ := by
    have h := mul_le_mul_of_nonneg_left ht2 hδ0.le
    rw [mul_add, mul_div_cancel₀ _ hδ0.ne', mul_one] at h
    exact h
  have hy0 : 0 ≤ c + δ * t := add_nonneg hc0.le (mul_nonneg hδ0.le (Nat.cast_nonneg t))
  have hy1 : c + δ * t < 1 := by linarith
  obtain ⟨N, hN⟩ := value s t
  refine ⟨c + δ * t, ⟨2 * (s + 1), 2 ^ s * t, by positivity,
    Nat.mul_pos (by positivity) htpos, ?_⟩, ?_⟩
  · rw [hN, Int.fract_add_natCast, ← hcdef, ← hδdef]
    exact (Int.fract_eq_self.mpr ⟨hy0, hy1⟩).symm
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
