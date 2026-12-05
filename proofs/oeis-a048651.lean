import OMAStatements.S_oeis_a048651
import Mathlib

namespace OMA.P_oeis_a048651

noncomputable section

open Filter Topology

private def P (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ j - 1)

private lemma P_zero : P 0 = 1 := by simp [P]

private lemma P_succ (n : ℕ) : P (n + 1) = P n * ((2 : ℝ) ^ (n + 1) - 1) := by
  unfold P
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert hnot, mul_comm]

private lemma P_one : P 1 = 1 := by
  rw [P_succ 0, P_zero]; norm_num

private lemma P_pos (n : ℕ) : 0 < P n := by
  induction n with
  | zero => rw [P_zero]; norm_num
  | succ k ih =>
    rw [P_succ]
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    exact mul_pos ih (by linarith)

private lemma inv_P_le (n : ℕ) : (P n)⁻¹ ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hbound : (2 : ℝ) ^ n ≤ 2 * P n := by
    induction n with
    | zero => rw [P_zero]; norm_num
    | succ k ih =>
      cases k with
      | zero => rw [P_one]; norm_num
      | succ m =>
        rw [P_succ]
        have hfac : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 2) - 1 := by
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
            have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          linarith
        have hPpos := (P_pos (m + 1)).le
        have hstep : (2 : ℝ) ^ (m + 1) * 2 ≤ (2 * P (m + 1)) * ((2 : ℝ) ^ (m + 2) - 1) :=
          mul_le_mul ih hfac (by norm_num) (by positivity)
        have hpow : (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (m + 1) * 2 := by ring
        linarith
  have hPpos := P_pos n
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [inv_eq_one_div, div_le_iff₀ hPpos]
  have h1 : (1 : ℝ) ≤ 2 * ((1 / 2 : ℝ) ^ n * P n) := by
    have hpow : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow]
    have := mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 h2pos.le)
    rw [inv_mul_cancel₀ h2pos.ne'] at this
    linarith
  linarith

private lemma P_two_mul_add_one (m : ℕ) :
    P (2 * m + 1) =
      ∏ i ∈ Finset.Icc 1 m, (((4 : ℝ) ^ i - 1) * (2 * (4 : ℝ) ^ i - 1)) := by
  induction m with
  | zero =>
    simp [P_one]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnot, ← ih]
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h1, P_succ, P_succ]
    have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * k + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      congr 1
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, h4, pow_succ]
    ring

private def qnum (N n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (N - j))

private lemma qnum_zero (N : ℕ) : qnum N 0 = 1 := by simp [qnum]

private lemma qnum_eq_zero_of_lt {N n : ℕ} (h : N < n) : qnum N n = 0 := by
  unfold qnum
  refine Finset.prod_eq_zero (Finset.mem_range.2 h) ?_
  simp

private lemma qnum_nonneg (N n : ℕ) : 0 ≤ qnum N n := by
  unfold qnum
  refine Finset.prod_nonneg fun j _ => ?_
  have h1 : (1 / 2 : ℝ) ^ (N - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma qnum_le_one (N n : ℕ) : qnum N n ≤ 1 := by
  unfold qnum
  refine Finset.prod_le_one (fun j _ => ?_) (fun j _ => ?_)
  · have h1 : (1 / 2 : ℝ) ^ (N - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - j) := by positivity
    linarith

private lemma qnum_succ_succ (N n : ℕ) :
    qnum (N + 1) (n + 1) = (1 - (1 / 2 : ℝ) ^ (N + 1)) * qnum N n := by
  unfold qnum
  rw [Finset.prod_range_succ']
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, mul_comm]

private lemma qnum_succ_right (N n : ℕ) :
    qnum N (n + 1) = qnum N n * (1 - (1 / 2 : ℝ) ^ (N - n)) := by
  unfold qnum
  rw [Finset.prod_range_succ]

private def qcoeff (N n : ℕ) : ℝ :=
  qnum N n / P n

private lemma qcoeff_zero (N : ℕ) : qcoeff N 0 = 1 := by
  simp [qcoeff, qnum_zero, P_zero]

private lemma qcoeff_eq_zero_of_lt {N n : ℕ} (h : N < n) : qcoeff N n = 0 := by
  simp [qcoeff, qnum_eq_zero_of_lt h]

private lemma qcoeff_pascal {N n : ℕ} (hn : n ≤ N) :
    qcoeff (N + 1) (n + 1) = qcoeff N (n + 1) + (1 / 2 : ℝ) ^ (N + 1) * qcoeff N n := by
  unfold qcoeff
  rw [qnum_succ_succ, qnum_succ_right, P_succ]
  have hPne : P n ≠ 0 := (P_pos n).ne'
  have h2ne : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    linarith
  have hpow : (1 / 2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (N - n) := by
    have h1 : (N + 1 : ℕ) = (N - n) + (n + 1) := by omega
    rw [h1, pow_add, mul_assoc, ← mul_pow]
    norm_num
  field_simp [hPne, h2ne]
  have hbr :
      1 - (1 / 2 : ℝ) ^ (N + 1) =
        (1 - (1 / 2 : ℝ) ^ (N - n)) + (1 / 2 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (n + 1) - 1) := by
    linarith [hpow]
  rw [hbr]
  ring

private lemma finite_q_binom (N : ℕ) (z : ℝ) :
    ∏ k ∈ Finset.range N, (1 + z * (1 / 2 : ℝ) ^ (k + 1)) =
      ∑ n ∈ Finset.range (N + 1), qcoeff N n * z ^ n := by
  induction N with
  | zero =>
    simp [qcoeff_zero]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one]
    have hS1 :
        ∑ n ∈ Finset.range (N + 1), qcoeff N n * z ^ n =
          1 + ∑ n ∈ Finset.range N, qcoeff N (n + 1) * z ^ (n + 1) := by
      rw [Finset.sum_range_succ', qcoeff_zero, pow_zero, mul_one, add_comm]
    have hS1_ext :
        ∑ n ∈ Finset.range N, qcoeff N (n + 1) * z ^ (n + 1) =
          ∑ n ∈ Finset.range (N + 1), qcoeff N (n + 1) * z ^ (n + 1) := by
      rw [Finset.sum_range_succ, qcoeff_eq_zero_of_lt (Nat.lt_succ_self N), zero_mul, add_zero]
    have hS2 :
        (∑ n ∈ Finset.range (N + 1), qcoeff N n * z ^ n) * (z * (1 / 2 : ℝ) ^ (N + 1)) =
          ∑ n ∈ Finset.range (N + 1), ((1 / 2 : ℝ) ^ (N + 1) * qcoeff N n) * z ^ (n + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_succ]
      ring
    have hRHS :
        ∑ n ∈ Finset.range (N + 1 + 1), qcoeff (N + 1) n * z ^ n =
          1 + ∑ n ∈ Finset.range (N + 1), qcoeff (N + 1) (n + 1) * z ^ (n + 1) := by
      rw [Finset.sum_range_succ', qcoeff_zero, pow_zero, mul_one, add_comm]
    rw [hS2, hS1, hS1_ext, hRHS, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    rw [qcoeff_pascal hle]
    ring

private lemma prod_eq_tsum_qcoeff (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * qcoeff N n := by
  have h1 := finite_q_binom N (-1)
  have hL :
      ∏ k ∈ Finset.range N, (1 + (-1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
        ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [one_div, inv_pow, div_eq_mul_inv, one_mul]
    ring
  rw [hL] at h1
  rw [h1, tsum_eq_sum (s := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun n _ => by ring
  · intro n hn
    have hlt : N < n := by
      rw [Finset.mem_range] at hn
      omega
    rw [qcoeff_eq_zero_of_lt hlt, mul_zero]

private lemma tendsto_qnum (n : ℕ) :
    Tendsto (fun N : ℕ => qnum N n) atTop (𝓝 1) := by
  unfold qnum
  have hprod :
      Tendsto (fun N : ℕ => ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (N - j)))
        atTop (𝓝 (∏ _j ∈ Finset.range n, (1 : ℝ))) := by
    refine tendsto_finsetProd (Finset.range n) fun j _ => ?_
    have hsub : Tendsto (fun N : ℕ => N - j) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b + j, fun N hN => by omega⟩
    have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N - j)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hsub
    simpa using tendsto_const_nhds.sub hpow
  simpa using hprod

private lemma summable_bound : Summable (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2

private lemma summable_euler : Summable (fun n : ℕ => (-1 : ℝ) ^ n / P n) := by
  refine Summable.of_norm_bounded summable_bound fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (P_pos n), one_div]
  exact inv_P_le n

private lemma tendsto_prod_to_euler_tsum :
    Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)))
      atTop (𝓝 (∑' n : ℕ, (-1 : ℝ) ^ n / P n)) := by
  have heq :
      (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1))) =
        (fun N : ℕ => ∑' n : ℕ, (-1 : ℝ) ^ n * qcoeff N n) := by
    ext N
    exact prod_eq_tsum_qcoeff N
  rw [heq]
  refine tendsto_tsum_of_dominated_convergence summable_bound ?_ ?_
  · intro n
    have h1 := (tendsto_qnum n).div_const (P n)
    have h2 := h1.const_mul ((-1 : ℝ) ^ n)
    simpa [qcoeff, div_eq_mul_inv, mul_assoc] using h2
  · refine Filter.Eventually.of_forall fun N n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    unfold qcoeff
    rw [abs_div, abs_of_nonneg (qnum_nonneg N n), abs_of_pos (P_pos n)]
    calc
      qnum N n / P n ≤ 1 / P n := div_le_div_of_nonneg_right (qnum_le_one N n) (P_pos n).le
      _ = (P n)⁻¹ := one_div _
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := inv_P_le n

private lemma hasProd_one_sub_inv_two_pow :
    HasProd (fun k : ℕ => 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1))
      (∏' k : ℕ, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1))) := by
  set f : ℕ → ℝ := fun k => 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)
  have hf_pos : ∀ k : ℕ, 0 < f k := by
    intro k
    dsimp only [f]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hle : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hf_le : ∀ k : ℕ, f k ≤ 1 := by
    intro k
    dsimp only [f]
    have : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by positivity
    linarith
  have hsumm_log : Summable (fun k : ℕ => Real.log (f k)) := by
    refine Summable.of_norm_bounded summable_bound fun k => ?_
    have hlog_nonpos : Real.log (f k) ≤ 0 := Real.log_nonpos (hf_pos k).le (hf_le k)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    set x := (1 : ℝ) / (2 : ℝ) ^ (k + 1)
    have hx_nonneg : 0 ≤ x := by positivity
    have hx_le : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have hfk : f k = 1 - x := rfl
    have h1mx_pos : 0 < 1 - x := by linarith
    have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
      have hlin : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_comm₀ h1mx_pos (by linarith)]
        have : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
        exact (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
      have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
        have := Real.add_one_le_exp (2 * x)
        linarith
      exact le_trans hlin hexp
    have hlog_ge : -(2 * x) ≤ Real.log (1 - x) := by
      have h1 := Real.log_le_log (inv_pos.2 h1mx_pos) hinv_le
      rw [Real.log_inv, Real.log_exp] at h1
      linarith
    have hx2 : 2 * x ≤ 2 * (1 / 2 : ℝ) ^ k := by
      have hx_eq : x = (1 / 2 : ℝ) ^ k * (1 / 2) := by
        dsimp only [x]
        rw [pow_succ, one_div, one_div, mul_inv, inv_pow]
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      linarith
    rw [hfk]
    linarith
  have hhasSum : HasSum (fun k : ℕ => Real.log (f k)) (∑' k : ℕ, Real.log (f k)) :=
    hsumm_log.hasSum
  have hhasProd : HasProd f (Real.exp (∑' k : ℕ, Real.log (f k))) := by
    have h1 : HasProd (fun k : ℕ => Real.exp (Real.log (f k))) (Real.exp (∑' k : ℕ, Real.log (f k))) := by
      rw [HasProd, HasSum] at *
      have hcomp := (Real.continuous_exp.tendsto _).comp hhasSum
      refine hcomp.congr fun s => ?_
      simp [Real.exp_sum]
    have hfn : (fun k : ℕ => Real.exp (Real.log (f k))) = f := by
      ext k
      exact Real.exp_log (hf_pos k)
    rwa [hfn] at h1
  rw [hhasProd.tprod_eq]
  exact hhasProd

private lemma tprod_eq_euler_tsum :
    ∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / P n := by
  have hrange : Tendsto Finset.range atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun s =>
      ⟨s.sup id + 1, fun N hN k hk =>
        Finset.mem_range.2 (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk) (by omega))⟩
  have h1 : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)))
      atTop (𝓝 (∏' k : ℕ, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)))) :=
    hasProd_one_sub_inv_two_pow.comp hrange
  exact tendsto_nhds_unique h1 tendsto_prod_to_euler_tsum

private def rhsTerm (k : ℕ) : ℝ :=
  ((4 : ℝ) ^ (k + 1) - 1) /
    (∏ i ∈ Finset.Icc 1 (k + 1), (((4 : ℝ) ^ i - 1) * (2 * (4 : ℝ) ^ i - 1)))

private lemma pair_euler_term (k : ℕ) :
    (-1 : ℝ) ^ (2 * (k + 1)) / P (2 * (k + 1)) +
      (-1 : ℝ) ^ (2 * (k + 1) + 1) / P (2 * (k + 1) + 1) =
    2 * rhsTerm k := by
  have heven : (-1 : ℝ) ^ (2 * (k + 1)) = 1 := by
    rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * (k + 1) + 1) = -1 := by
    rw [pow_succ, heven]; norm_num
  rw [heven, hodd]
  unfold rhsTerm
  rw [← P_two_mul_add_one (k + 1), P_succ (2 * (k + 1))]
  have hPne : P (2 * (k + 1)) ≠ 0 := (P_pos _).ne'
  have h2ne : (2 : ℝ) ^ (2 * (k + 1) + 1) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (2 * (k + 1) + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * (k + 1) + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    linarith
  have h4 : (2 : ℝ) ^ (2 * (k + 1) + 1) = 2 * (4 : ℝ) ^ (k + 1) := by
    rw [pow_succ, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    ring
  field_simp [hPne, h2ne]
  rw [h4]
  ring

private lemma partial_sum_euler_eq_rhs (K : ℕ) :
    ∑ n ∈ Finset.range (2 * (K + 1)), (-1 : ℝ) ^ n / P n =
      2 * ∑ k ∈ Finset.range K, rhsTerm k := by
  induction K with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [P_zero, P_one]
  | succ K ih =>
    have h1 : 2 * (K + 1 + 1) = 2 * (K + 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, ih,
      pair_euler_term K, Finset.sum_range_succ, mul_add]

private lemma summable_rhsTerm : Summable rhsTerm := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_bound
  · unfold rhsTerm
    rw [← P_two_mul_add_one (k + 1)]
    have hnum : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) - 1 := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      linarith
    exact div_nonneg hnum (P_pos _).le
  · have hpair := pair_euler_term k
    have heven : (-1 : ℝ) ^ (2 * (k + 1)) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * (k + 1) + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd] at hpair
    have hPpos1 := P_pos (2 * (k + 1) + 1)
    have hle1 : 2 * rhsTerm k ≤ (P (2 * (k + 1)))⁻¹ := by
      have hneg : (-1 : ℝ) / P (2 * (k + 1) + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) hPpos1.le
      rw [← hpair, one_div]
      linarith
    have hle2 : (P (2 * (k + 1)))⁻¹ ≤ 2 * (1 / 2 : ℝ) ^ (2 * (k + 1)) := inv_P_le _
    have hle3 : (1 / 2 : ℝ) ^ (2 * (k + 1)) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith

private lemma main_proof :
    ∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
      2 * ∑' (k : ℕ), ((4 : ℝ) ^ (k + 1) - 1) /
        (∏ i ∈ Finset.Icc 1 (k + 1), (((4 : ℝ) ^ i - 1) * (2 * (4 : ℝ) ^ i - 1))) := by
  rw [tprod_eq_euler_tsum]
  have hL :
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (2 * (K + 1)), (-1 : ℝ) ^ n / P n)
        atTop (𝓝 (∑' n : ℕ, (-1 : ℝ) ^ n / P n)) := by
    have hsub : Tendsto (fun K : ℕ => 2 * (K + 1)) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun K hK => by omega⟩
    exact summable_euler.hasSum.tendsto_sum_nat.comp hsub
  have hR :
      Tendsto (fun K : ℕ => 2 * ∑ k ∈ Finset.range K, rhsTerm k)
        atTop (𝓝 (2 * ∑' k : ℕ, rhsTerm k)) :=
    summable_rhsTerm.hasSum.tendsto_sum_nat.const_mul 2
  have hEq :
      (fun K : ℕ => ∑ n ∈ Finset.range (2 * (K + 1)), (-1 : ℝ) ^ n / P n) =
        (fun K : ℕ => 2 * ∑ k ∈ Finset.range K, rhsTerm k) := by
    ext K
    exact partial_sum_euler_eq_rhs K
  rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

end

end OMA.P_oeis_a048651

theorem OMA.solution : type_of% @OMA.S_oeis_a048651.main :=
  OMA.P_oeis_a048651.main_proof
