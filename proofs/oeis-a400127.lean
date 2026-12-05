import OMAStatements.S_oeis_a400127

open OMA.S_oeis_a400127

namespace OMA.P_a400127

lemma core (α L U : ℝ) (hα : 0 < α) (hL : 0 ≤ L) (hLU : L < U)
    (hne : ∀ q : ℕ, ∀ p : ℤ, 0 < q → (q : ℝ) * α ≠ p) :
    ∃ k : ℕ, ∃ j : ℤ, 0 ≤ j ∧ (j : ℝ) + L ≤ k * α ∧ (k : ℝ) * α < j + U := by
  let δ := min (U - L) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ U - L := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < N := by exact_mod_cast lt_trans (by positivity : (0 : ℝ) < 1 / δ) hN
  obtain ⟨q, hq, -, hqe⟩ := Real.exists_nat_abs_mul_sub_round_le α hN0
  let p := round ((q : ℝ) * α)
  let e := (q : ℝ) * α - p
  have hea : |e| < δ := lt_of_le_of_lt hqe (by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ] at hN; nlinarith)
  have he0 : e ≠ 0 := fun h0 => hne q p hq (by dsimp [e] at h0; linarith)
  have hqα : α ≤ q * α := le_mul_of_one_le_left hα.le (by exact_mod_cast hq)
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · let f := -e
    have hf : 0 < f := by dsimp [f]; linarith
    have hfδ : f < δ := by rw [abs_of_neg hneg] at hea; exact hea
    let N0 := ⌈2 * U⌉₊
    have hN0U : 2 * U ≤ N0 := Nat.le_ceil _
    have hx : 0 ≤ ((N0 : ℝ) - U) / f := div_nonneg (by linarith) hf.le
    let m := ⌊((N0 : ℝ) - U) / f⌋₊ + 1
    have hA : (N0 : ℝ) - U < m * f := by
      rw [← div_lt_iff₀ hf]; push_cast [m]; exact Nat.lt_floor_add_one _
    have hB : (m : ℝ) * f ≤ (N0 : ℝ) - U + f := by
      rw [← le_div_iff₀ hf, add_div, div_self hf.ne']; push_cast [m]; linarith [Nat.floor_le hx]
    have hp1 : (1 : ℤ) ≤ p := by
      have : (0 : ℤ) < p := by exact_mod_cast show (0 : ℝ) < p by dsimp [e] at hneg; linarith
      omega
    have hmN : N0 ≤ m := by exact_mod_cast show (N0 : ℝ) ≤ m by nlinarith
    have heq : (m : ℝ) * q * α = m * p - m * f := by dsimp [f, e]; ring
    refine ⟨m * q, (m : ℤ) * p - N0, by nlinarith, ?_, ?_⟩ <;> (push_cast; linarith)
  · have heδ : e < δ := by rw [abs_of_pos hpos] at hea; exact hea
    have hp0 : (0 : ℤ) ≤ p := by
      have : (-1 : ℤ) < p := by exact_mod_cast show (-1 : ℝ) < p by dsimp [e] at heδ; linarith
      omega
    let m := ⌈L / e⌉₊
    have hm1 : L ≤ m * e := by rw [← div_le_iff₀ hpos]; exact Nat.le_ceil _
    have hm2 : (m : ℝ) * e < L + e := by
      rw [← lt_div_iff₀ hpos, add_div, div_self hpos.ne']
      exact Nat.ceil_lt_add_one (div_nonneg hL hpos.le)
    have heq : (m : ℝ) * q * α = m * p + m * e := by dsimp [e]; ring
    refine ⟨m * q, (m : ℤ) * p, by positivity, ?_, ?_⟩ <;> (push_cast; linarith)

lemma hne3 (q : ℕ) (p : ℤ) (hq : 0 < q) (h : (q : ℝ) * (Real.log 3 / Real.log 2) = p) : False := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have key : (q : ℝ) * Real.log 3 = p * Real.log 2 := by field_simp at h; linarith
  have hp : 0 ≤ p := by
    by_contra hc; have : (p : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hc
    have : (0 : ℝ) < q := by exact_mod_cast hq
    nlinarith
  lift p to ℕ using hp
  have e2 : (3 : ℝ) ^ q = (2 : ℝ) ^ p := Real.log_injOn_pos (by simp) (by simp)
    (by rw [Real.log_pow, Real.log_pow]; push_cast at key; linarith)
  have e3 : 3 ^ q = 2 ^ p := by exact_mod_cast e2
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hq; simp at e3; omega
  · have a1 : 3 ^ q % 2 = 1 := by rw [Nat.pow_mod]; simp
    have a2 : 2 ^ p % 2 = 0 := by rw [Nat.pow_mod, Nat.mod_self, Nat.zero_pow hp0]
    omega

lemma word (n w : ℕ) (hw : w < 2 ^ n) : ∃ k : ℕ, occurs n w (3 ^ k) := by
  let A := 2 ^ n + w
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast show 1 ≤ A by dsimp [A]; have := Nat.one_le_two_pow (n := n); omega
  obtain ⟨k, j, hj, hlo, hhi⟩ := core (Real.log 3 / Real.log 2) (Real.log A / Real.log 2)
    (Real.log ((A : ℝ) + 1) / Real.log 2) (div_pos h3 h2) (div_nonneg (Real.log_nonneg hA1) h2.le)
    (div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith)) h2) hne3
  lift j to ℕ using hj
  have lo : 2 ^ j * A ≤ 3 ^ k := by
    exact_mod_cast show (2 : ℝ) ^ j * A ≤ 3 ^ k from
      (Real.log_le_log_iff (by positivity) (by positivity)).mp (by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have := mul_le_mul_of_nonneg_right hlo h2.le; field_simp at this; push_cast at this ⊢; linarith)
  have hi : 3 ^ k < 2 ^ j * (A + 1) := by
    exact_mod_cast show (3 : ℝ) ^ k < 2 ^ j * ((A : ℝ) + 1) from
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have := mul_lt_mul_of_pos_right hhi h2; field_simp at this; push_cast at this ⊢; linarith)
  refine ⟨k, j, ?_, ?_⟩
  · calc 2 ^ (j + n - 1) ≤ 2 ^ (j + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ j * 2 ^ n := pow_add _ _ _
      _ ≤ 2 ^ j * A := Nat.mul_le_mul_left _ (by dsimp [A]; omega)
      _ ≤ 3 ^ k := lo
  · have hdiv : 3 ^ k / 2 ^ j = A := Nat.div_eq_of_lt_le (by linarith) (by linarith)
    rw [hdiv]; dsimp [A]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hw]

end OMA.P_a400127

theorem OMA.solution : type_of% @OMA.S_oeis_a400127.main := by
  intro n _
  choose g hg using fun w : Fin (2 ^ n) => OMA.P_a400127.word n w.1 w.2
  exact ⟨∑ w : Fin (2 ^ n), g w, fun w hw =>
    ⟨g ⟨w, hw⟩, Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _), hg ⟨w, hw⟩⟩⟩
