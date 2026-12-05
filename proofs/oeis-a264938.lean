import OMAStatements.S_oeis_a264938
import Mathlib

namespace OMA.P_oeis_a264938

open Filter Topology

/-- The sum of 1/i^2 over i < N (the term at i = 0 is 0). -/
noncomputable def S (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, 1 / (i : ℝ) ^ 2

noncomputable def G (x : ℝ) : ℝ := 1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)

noncomputable def g (x : ℝ) : ℝ := G x - 1 / (30 * x ^ 5)

lemma G_step (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ G x - G (x + 1) := by
  have h : G x - G (x + 1) - 1 / (x + 1) ^ 2 = 1 / (6 * x ^ 3 * (x + 1) ^ 3) := by
    unfold G; field_simp; ring
  have h2 : 0 < 1 / (6 * x ^ 3 * (x + 1) ^ 3) := by positivity
  linarith

lemma g_step (x : ℝ) (hx : 0 < x) : g x - g (x + 1) ≤ 1 / (x + 1) ^ 2 := by
  have h : 1 / (x + 1) ^ 2 - (g x - g (x + 1)) =
      (5 * x ^ 2 + 5 * x + 1) / (30 * x ^ 5 * (x + 1) ^ 5) := by
    unfold g G; field_simp; ring
  have h2 : 0 < (5 * x ^ 2 + 5 * x + 1) / (30 * x ^ 5 * (x + 1) ^ 5) := by positivity
  linarith

lemma G_eq (x : ℝ) (hx : 0 < x) : 1 / x - G x = (3 * x - 1) / (6 * x ^ 3) := by
  unfold G; field_simp; ring

lemma g_eq (x : ℝ) (hx : 0 < x) : 1 / x - g x = (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := by
  unfold g G; field_simp; ring

lemma G_nonneg (x : ℝ) (hx : 1 ≤ x) : 0 ≤ G x := by
  have hx0 : 0 < x := by linarith
  have h : G x = (6 * x * (x - 1) + 3 * x + 1) / (6 * x ^ 3) := by
    unfold G; field_simp; ring
  rw [h]
  apply div_nonneg _ (by positivity)
  nlinarith

lemma g_le (x : ℝ) (hx : 1 ≤ x) : g x ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  have h := g_eq x hx0
  have h2 : 0 ≤ (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := by
    apply div_nonneg _ (by positivity)
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x - 1)]
  linarith

lemma S_succ (N : ℕ) : S (N + 1) = S N + 1 / (N : ℝ) ^ 2 := by
  unfold S; rw [Finset.sum_range_succ]

lemma up (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    S (m + (n + 1)) - S (n + 1) ≤ G n - G ((m + n : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n)
    have h := G_step ((m + n : ℕ) : ℝ) hpos
    have e1 : m + 1 + (n + 1) = (m + (n + 1)) + 1 := by ring
    have e2 : ((m + 1 + n : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 := by push_cast; ring
    have e3 : ((m + (n + 1) : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e1, S_succ, e2, e3]
    linarith

lemma lo (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    g n - g ((m + n : ℕ) : ℝ) ≤ S (m + (n + 1)) - S (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n)
    have h := g_step ((m + n : ℕ) : ℝ) hpos
    have e1 : m + 1 + (n + 1) = (m + (n + 1)) + 1 := by ring
    have e2 : ((m + 1 + n : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 := by push_cast; ring
    have e3 : ((m + (n + 1) : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e1, S_succ, e2, e3]
    linarith

lemma tendsto_S : Tendsto S atTop (𝓝 (Real.pi ^ 2 / 6)) :=
  hasSum_zeta_two.tendsto_sum_nat

lemma tail_le (n : ℕ) (hn : 1 ≤ n) : Real.pi ^ 2 / 6 - S (n + 1) ≤ G n := by
  have ht : Tendsto (fun m : ℕ => S (m + (n + 1)) - S (n + 1)) atTop
      (𝓝 (Real.pi ^ 2 / 6 - S (n + 1))) :=
    ((tendsto_add_atTop_iff_nat (n + 1)).2 tendsto_S).sub_const _
  refine le_of_tendsto' ht fun m => ?_
  have h1 := up n hn m
  have h2 := G_nonneg ((m + n : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ m + n))
  linarith

lemma tail_ge (n : ℕ) (hn : 1 ≤ n) : g n ≤ Real.pi ^ 2 / 6 - S (n + 1) := by
  have h0 : Tendsto (fun m : ℕ => 1 / ((m + n : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat n).2 tendsto_one_div_atTop_nhds_zero_nat
  have ht : Tendsto (fun m : ℕ => S (m + (n + 1)) - S (n + 1) + 1 / ((m + n : ℕ) : ℝ)) atTop
      (𝓝 (Real.pi ^ 2 / 6 - S (n + 1) + 0)) :=
    (((tendsto_add_atTop_iff_nat (n + 1)).2 tendsto_S).sub_const _).add h0
  rw [add_zero] at ht
  refine ge_of_tendsto' ht fun m => ?_
  have h1 := lo n hn m
  have h2 := g_le ((m + n : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ m + n))
  linarith

lemma S_eq (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 = S (n + 1) := by
  unfold S
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp
  rfl

lemma main_ge_two (n : ℕ) (hn : 2 ≤ n) :
    S_oeis_a264938.A248121 n = S_oeis_a264938.a (-(n : ℤ)) := by
  have hn0 : n ≠ 0 := by omega
  unfold S_oeis_a264938.A248121 S_oeis_a264938.a
  rw [if_neg hn0, S_eq]
  obtain ⟨q, hq, hq1, hq2⟩ : ∃ q : ℤ, (-(n : ℤ)) / 3 = q ∧ 3 * q ≤ -(n : ℤ) ∧ -(n : ℤ) - 2 ≤ 3 * q :=
    ⟨_, rfl, by omega, by omega⟩
  rw [hq]
  have hx : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hq1' : 3 * (q : ℝ) ≤ -(n : ℝ) := by exact_mod_cast hq1
  have hq2' : -(n : ℝ) - 2 ≤ 3 * (q : ℝ) := by exact_mod_cast hq2
  have hU := tail_le n (by omega)
  have hL := tail_ge n (by omega)
  have eG := G_eq (n : ℝ) hx0
  have eg := g_eq (n : ℝ) hx0
  set x : ℝ := (n : ℝ) with hxdef
  set D : ℝ := 1 / x - Real.pi ^ 2 / 6 + S (n + 1) with hD
  have hDlo : (3 * x - 1) / (6 * x ^ 3) ≤ D := by rw [← eG]; linarith
  have hDhi : D ≤ (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := by rw [← eg]; linarith
  have hlopos : 0 < (3 * x - 1) / (6 * x ^ 3) := by
    apply div_pos (by linarith) (by positivity)
  have hDpos : 0 < D := lt_of_lt_of_le hlopos hDlo
  have hF : (((-(n : ℤ)) * (2 * (-(n : ℤ)) - 1) + q : ℤ) : ℝ) = x * (2 * x + 1) + q := by
    push_cast; ring
  rw [Int.floor_eq_iff, hF]
  constructor
  · rw [le_div_iff₀ hDpos]
    have hFnn : 0 ≤ x * (2 * x + 1) + q := by nlinarith
    have hFle : x * (2 * x + 1) + q ≤ 2 * x ^ 2 + 2 * x / 3 := by nlinarith
    have hhi : (2 * x ^ 2 + 2 * x / 3) * ((15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by positivity)]
      nlinarith [mul_pos hx0 hx0, mul_pos (mul_pos hx0 hx0) hx0]
    have hhipos : 0 ≤ (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := le_trans hDpos.le hDhi
    calc (x * (2 * x + 1) + q) * D
        ≤ (x * (2 * x + 1) + q) * ((15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5)) :=
          mul_le_mul_of_nonneg_left hDhi hFnn
      _ ≤ (2 * x ^ 2 + 2 * x / 3) * ((15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5)) :=
          mul_le_mul_of_nonneg_right hFle hhipos
      _ ≤ 1 := hhi
  · rw [div_lt_iff₀ hDpos]
    have hFge : 2 * x ^ 2 + 2 * x / 3 + 1 / 3 ≤ x * (2 * x + 1) + q + 1 := by nlinarith
    have hpos : 0 < 2 * x ^ 2 + 2 * x / 3 + 1 / 3 := by positivity
    have hlo : 1 < (2 * x ^ 2 + 2 * x / 3 + 1 / 3) * ((3 * x - 1) / (6 * x ^ 3)) := by
      rw [← mul_div_assoc, one_lt_div (by positivity)]
      nlinarith
    calc (1 : ℝ) < (2 * x ^ 2 + 2 * x / 3 + 1 / 3) * ((3 * x - 1) / (6 * x ^ 3)) := hlo
      _ ≤ (2 * x ^ 2 + 2 * x / 3 + 1 / 3) * D := mul_le_mul_of_nonneg_left hDlo hpos.le
      _ ≤ (x * (2 * x + 1) + q + 1) * D := mul_le_mul_of_nonneg_right hFge hDpos.le

lemma main_one : S_oeis_a264938.A248121 1 = S_oeis_a264938.a (-((1 : ℕ) : ℤ)) := by
  unfold S_oeis_a264938.A248121 S_oeis_a264938.a
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_d2
  have hp1 : 9 < Real.pi ^ 2 := by nlinarith
  have hp2 : Real.pi ^ 2 < 10 := by nlinarith
  simp only [one_ne_zero, if_false, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
  have hD : 0 < 1 / (1 : ℝ) - Real.pi ^ 2 / 6 + 1 / (1 : ℝ) ^ 2 := by norm_num; linarith
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hD]; norm_num; linarith
  · rw [div_lt_iff₀ hD]; norm_num; linarith

end OMA.P_oeis_a264938

theorem OMA.solution : type_of% @OMA.S_oeis_a264938.main := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    exact OMA.P_oeis_a264938.main_one
  · exact OMA.P_oeis_a264938.main_ge_two n h
