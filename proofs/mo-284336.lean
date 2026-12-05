import OMAStatements.S_mo_284336

open Finset Real

namespace OMA.MO284336

private lemma bernoulli_rpow_aux {a β : ℝ} (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    a ^ β ≤ β * a + (1 - β) := by
  set c : ℝ := a ^ β
  have hc : 0 < c := rpow_pos_of_pos ha β
  have h1 : log (a / c) ≤ a / c - 1 := log_le_sub_one_of_pos (div_pos ha hc)
  have h2 : log (1 / c) ≤ 1 / c - 1 := log_le_sub_one_of_pos (div_pos one_pos hc)
  rw [log_div ha.ne' hc.ne'] at h1
  rw [log_div one_ne_zero hc.ne', log_one, zero_sub] at h2
  have h1' : β * (log a - log c) ≤ β * (a / c - 1) :=
    mul_le_mul_of_nonneg_left h1 hβ0
  have h2' : (1 - β) * (-log c) ≤ (1 - β) * (1 / c - 1) :=
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hβ1)
  have hsum := add_le_add h1' h2'
  have hlhs : β * (log a - log c) + (1 - β) * (-log c) = 0 := by
    have hlogc : log c = β * log a := by
      simp only [c, rpow_def_of_pos ha, log_exp]
      ring
    rw [hlogc]
    ring
  have hrhs : β * (a / c - 1) + (1 - β) * (1 / c - 1) = (β * a + (1 - β)) / c - 1 := by
    field_simp
    ring
  rw [hlhs, hrhs] at hsum
  have hdiv : 1 ≤ (β * a + (1 - β)) / c := by linarith
  exact (one_le_div hc).mp hdiv

private lemma rpow_succ_sub_le {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 1 ≤ α) :
    (k : ℝ) ^ α - ((k - 1 : ℕ) : ℝ) ^ α ≤ α * (k : ℝ) ^ (α - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_nonneg : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hpow_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) ^ α := rpow_nonneg hk1_nonneg α
  have hpow_split : (k : ℝ) ^ α = (k : ℝ) * (k : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, rpow_add hk_pos, rpow_one]
  by_cases hka : (k : ℝ) ≤ α
  · calc
      (k : ℝ) ^ α - ((k - 1 : ℕ) : ℝ) ^ α ≤ (k : ℝ) ^ α := sub_le_self _ hpow_nonneg
      _ = (k : ℝ) * (k : ℝ) ^ (α - 1) := hpow_split
      _ ≤ α * (k : ℝ) ^ (α - 1) := by
        gcongr
  · push Not at hka
    have ha : 0 < 1 - α / (k : ℝ) := by
      rw [sub_pos, div_lt_one hk_pos]
      exact hka
    have hβ0 : 0 ≤ 1 / α := by positivity
    have hβ1 : 1 / α ≤ 1 := div_le_self zero_le_one hα
    have hbern := bernoulli_rpow_aux ha hβ0 hβ1
    have hlin : 1 / α * (1 - α / (k : ℝ)) + (1 - 1 / α) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hk]
      field_simp [hk_pos.ne', hα_pos.ne']
      ring
    rw [hlin] at hbern
    have hrpow_le : (1 - α / (k : ℝ)) ≤ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ α := by
      have h1 := rpow_le_rpow (rpow_nonneg ha.le _) hbern hα_pos.le
      rwa [← rpow_mul ha.le, one_div_mul_cancel hα_pos.ne', rpow_one] at h1
    rw [div_rpow hk1_nonneg hk_pos.le] at hrpow_le
    have hkα_pos : 0 < (k : ℝ) ^ α := rpow_pos_of_pos hk_pos α
    have hmul := mul_le_mul_of_nonneg_right hrpow_le hkα_pos.le
    rw [div_mul_cancel₀ _ hkα_pos.ne'] at hmul
    have hsub : (1 - α / (k : ℝ)) * (k : ℝ) ^ α = (k : ℝ) ^ α - α * (k : ℝ) ^ (α - 1) := by
      rw [sub_mul, one_mul, hpow_split]
      field_simp [hk_pos.ne']
    rw [hsub] at hmul
    linarith

private lemma rpow_le_sum_rpow_sub_one (r : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    (r : ℝ) ^ α ≤ α * ∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) ^ (α - 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hsum :
      ∑ j ∈ Finset.range r, (((j + 1 : ℕ) : ℝ) ^ α - ((j : ℕ) : ℝ) ^ α) ≤
        ∑ j ∈ Finset.range r, α * ((j + 1 : ℕ) : ℝ) ^ (α - 1) := by
    refine Finset.sum_le_sum fun j _ => ?_
    simpa [Nat.add_sub_cancel] using rpow_succ_sub_le (Nat.succ_pos j) hα
  rw [Finset.sum_range_sub (fun j => ((j : ℕ) : ℝ) ^ α) r, Nat.cast_zero,
    zero_rpow hα_pos.ne', sub_zero, ← Finset.mul_sum] at hsum
  exact hsum

private lemma normalizer_pos {r : ℕ} (hr : 0 < r) (q : ℝ) :
    0 < OMA.S_mo_284336.normalizer r q := by
  unfold OMA.S_mo_284336.normalizer
  refine Finset.sum_pos' (fun j _ => rpow_nonneg (Nat.cast_nonneg _) q) ?_
  refine ⟨0, Finset.mem_range.mpr hr, ?_⟩
  simp

private lemma normalizer_le {r : ℕ} (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    OMA.S_mo_284336.normalizer r q ≤ (r : ℝ) ^ (q + 1) := by
  unfold OMA.S_mo_284336.normalizer
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  calc
    ∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) ^ q
      ≤ ∑ _j ∈ Finset.range r, (r : ℝ) ^ q := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine rpow_le_rpow (Nat.cast_nonneg _) ?_ hq
        exact Nat.cast_le.mpr (Finset.mem_range.mp hj)
    _ = (r : ℝ) * (r : ℝ) ^ q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (r : ℝ) ^ (q + 1) := by
        rw [add_comm, rpow_add hr_pos, rpow_one]

private lemma sum_range_reflect_pow (r : ℕ) (e : ℝ) :
    ∑ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) ^ e =
      ∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) ^ e := by
  rw [← Finset.sum_range_reflect (fun j => ((j + 1 : ℕ) : ℝ) ^ e) r]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j < r := Finset.mem_range.mp hj
  congr 1
  norm_cast
  omega

private lemma avg_prefix_ge_avg_all {r m : ℕ} (hm : m < r) {e : ℝ} (he : 0 ≤ e) :
    ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) ^ e ≤
      (r : ℝ) * ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ e := by
  let f : ℕ → ℝ := fun j => ((r - j : ℕ) : ℝ) ^ e
  have hm1 : m + 1 ≤ r := hm
  have hsplit : ∑ j ∈ Finset.range r, f j =
      ∑ j ∈ Finset.range (m + 1), f j + ∑ j ∈ Finset.Ico (m + 1) r, f j := by
    rw [← Finset.sum_range_add_sum_Ico f hm1]
  have hA : ((m + 1 : ℕ) : ℝ) * f m ≤ ∑ j ∈ Finset.range (m + 1), f j := by
    calc
      ((m + 1 : ℕ) : ℝ) * f m = ∑ _j ∈ Finset.range (m + 1), f m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (m + 1), f j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine rpow_le_rpow (Nat.cast_nonneg _) ?_ he
        exact Nat.cast_le.mpr (Nat.sub_le_sub_left hjm r)
  have hB : ∑ j ∈ Finset.Ico (m + 1) r, f j ≤ ((r - (m + 1) : ℕ) : ℝ) * f m := by
    calc
      ∑ j ∈ Finset.Ico (m + 1) r, f j ≤ ∑ _j ∈ Finset.Ico (m + 1) r, f m := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hmj : m ≤ j := Nat.le_of_lt (Finset.mem_Ico.mp hj).1
        refine rpow_le_rpow (Nat.cast_nonneg _) ?_ he
        exact Nat.cast_le.mpr (Nat.sub_le_sub_left hmj r)
      _ = ((r - (m + 1) : ℕ) : ℝ) * f m := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hr_eq : (r : ℝ) = ((m + 1 : ℕ) : ℝ) + ((r - (m + 1) : ℕ) : ℝ) := by
    norm_cast
    omega
  change ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range r, f j ≤
    (r : ℝ) * ∑ j ∈ Finset.range (m + 1), f j
  rw [hsplit, hr_eq]
  have h1 : ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Ico (m + 1) r, f j ≤
      ((m + 1 : ℕ) : ℝ) * (((r - (m + 1) : ℕ) : ℝ) * f m) :=
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  have h2 : ((r - (m + 1) : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * f m) ≤
      ((r - (m + 1) : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 1), f j :=
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  linarith

private lemma series_eq_sum_div (r : ℕ) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hr : 0 < r) :
    OMA.S_mo_284336.series r p q =
      ∑ m ∈ Finset.range r,
        (OMA.S_mo_284336.normalizer r q) ^ (1 / p) /
          ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) := by
  have hN_pos : 0 < OMA.S_mo_284336.normalizer r q := normalizer_pos hr q
  have hqp : q * (1 / p) = q - 1 := by
    have hq_ne : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have h1p : 1 / p = 1 - 1 / q := by linarith
    rw [h1p]
    field_simp [hq_ne]
  unfold OMA.S_mo_284336.series
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_lt : m < r := Finset.mem_range.mp hm
  have hinner :
      ∑ j ∈ Finset.range (m + 1),
        ((((r - j : ℕ) : ℝ) ^ q) / OMA.S_mo_284336.normalizer r q) ^ (1 / p) =
      (∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1)) /
        (OMA.S_mo_284336.normalizer r q) ^ (1 / p) := by
    rw [div_eq_mul_inv (∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbase_nonneg : 0 ≤ ((r - j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [div_rpow (rpow_nonneg hbase_nonneg q) hN_pos.le, ← rpow_mul hbase_nonneg, hqp,
      div_eq_mul_inv _ ((OMA.S_mo_284336.normalizer r q) ^ (1 / p))]
  rw [hinner, inv_div]

end OMA.MO284336

theorem OMA.solution : type_of% @OMA.S_mo_284336.main := by
  intro r p q hr hp hq hpq
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1_pos : 0 < q + 1 := by linarith
  have hqm1_nonneg : 0 ≤ q - 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h1p_pos : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have hqp : q / p = q - 1 := by
    have h1p : 1 / p = 1 - 1 / q := by linarith
    calc
      q / p = q * (1 / p) := by ring
      _ = q * (1 - 1 / q) := by rw [h1p]
      _ = q - 1 := by field_simp [hq_pos.ne']
  have hexp_diff : (q + 1) / p - (q - 1) = 1 / p := by
    have : (q + 1) / p = q / p + 1 / p := by ring
    linarith
  have hN_pos : 0 < OMA.S_mo_284336.normalizer r q := OMA.MO284336.normalizer_pos hr q
  have hN_lb : (r : ℝ) ^ (q + 1) / (q + 1) ≤ OMA.S_mo_284336.normalizer r q := by
    have h := OMA.MO284336.rpow_le_sum_rpow_sub_one r (show 1 ≤ q + 1 by linarith)
    simp only [add_sub_cancel_right] at h
    change (r : ℝ) ^ (q + 1) ≤ (q + 1) * OMA.S_mo_284336.normalizer r q at h
    exact (div_le_iff₀' hq1_pos).mpr h
  have hN_ub : OMA.S_mo_284336.normalizer r q ≤ (r : ℝ) ^ (q + 1) :=
    OMA.MO284336.normalizer_le hr hq_pos.le
  have hN1p_lb :
      (q + 1) ^ (-(1 / p)) * (r : ℝ) ^ ((q + 1) / p) ≤
        (OMA.S_mo_284336.normalizer r q) ^ (1 / p) := by
    have h1 := rpow_le_rpow (div_nonneg (rpow_nonneg hr_pos.le _) hq1_pos.le) hN_lb h1p_pos.le
    rw [div_rpow (rpow_nonneg hr_pos.le _) hq1_pos.le, ← rpow_mul hr_pos.le] at h1
    have hdiv : ((r : ℝ) ^ ((q + 1) * (1 / p))) / (q + 1) ^ (1 / p) =
        (q + 1) ^ (-(1 / p)) * (r : ℝ) ^ ((q + 1) / p) := by
      rw [rpow_neg hq1_pos.le, inv_mul_eq_div, mul_one_div]
    rwa [hdiv] at h1
  have hN1p_ub :
      (OMA.S_mo_284336.normalizer r q) ^ (1 / p) ≤ (r : ℝ) ^ ((q + 1) / p) := by
    have h1 := rpow_le_rpow hN_pos.le hN_ub h1p_pos.le
    rwa [← rpow_mul hr_pos.le, mul_one_div] at h1
  have hseries := OMA.MO284336.series_eq_sum_div r hp hq hpq hr
  have hrpow_div :
      (r : ℝ) ^ ((q + 1) / p) / (r : ℝ) ^ (q - 1) = (r : ℝ) ^ (1 / p) := by
    rw [← rpow_sub hr_pos, hexp_diff]
  constructor
  · rw [hseries]
    unfold OMA.S_mo_284336.harmonic
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < r := Finset.mem_range.mp hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hden_pos :
        0 < ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) := by
      refine Finset.sum_pos' (fun j _ => rpow_nonneg (Nat.cast_nonneg _) _) ?_
      refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩
      simpa using rpow_pos_of_pos hr_pos (q - 1)
    have hden_ub :
        ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) ≤
          ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1) := by
      calc
        ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1)
          ≤ ∑ _j ∈ Finset.range (m + 1), (r : ℝ) ^ (q - 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine rpow_le_rpow (Nat.cast_nonneg _) ?_ hqm1_nonneg
            exact Nat.cast_le.mpr (Nat.sub_le r j)
        _ = ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep1 :
        ((q + 1) ^ (-(1 / p)) * (r : ℝ) ^ ((q + 1) / p)) /
            (((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1)) ≤
          (OMA.S_mo_284336.normalizer r q) ^ (1 / p) /
            ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) := by
      refine div_le_div₀ (by positivity) hN1p_lb hden_pos hden_ub
    have hstep2 :
        (q + 1) ^ (-(1 / p)) * (r : ℝ) ^ (1 / p) * (1 / ((m + 1 : ℕ) : ℝ)) =
          ((q + 1) ^ (-(1 / p)) * (r : ℝ) ^ ((q + 1) / p)) /
            (((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1)) := by
      rw [← hrpow_div]
      field_simp [hm1_pos.ne', (rpow_pos_of_pos hr_pos (q - 1)).ne']
    linarith
  · rw [hseries]
    unfold OMA.S_mo_284336.harmonic
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < r := Finset.mem_range.mp hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsum_all_lb :
        (r : ℝ) ^ q ≤ q * ∑ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) ^ (q - 1) := by
      rw [OMA.MO284336.sum_range_reflect_pow r (q - 1)]
      exact OMA.MO284336.rpow_le_sum_rpow_sub_one r hq.le
    have havg := OMA.MO284336.avg_prefix_ge_avg_all hm_lt hqm1_nonneg
    have hden_lb_mul :
        ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ q ≤
          q * (r : ℝ) * ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) := by
      calc
        ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ q
          ≤ ((m + 1 : ℕ) : ℝ) * (q * ∑ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left hsum_all_lb (Nat.cast_nonneg _)
        _ = q * (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) ^ (q - 1)) := by
            ring
        _ ≤ q * ((r : ℝ) * ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left havg hq_pos.le
        _ = q * (r : ℝ) * ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) := by
            ring
    have hden_lb :
        ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1) / q ≤
          ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) := by
      have hqr_pos : 0 < q * (r : ℝ) := mul_pos hq_pos hr_pos
      rw [div_le_iff₀ hq_pos]
      have hrq_split : (r : ℝ) ^ q = (r : ℝ) * (r : ℝ) ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by ring, rpow_add hr_pos, rpow_one]
      have hden_lb_mul' :
          (r : ℝ) * (((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1)) ≤
            (r : ℝ) * (q * ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1)) := by
        calc
          (r : ℝ) * (((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1))
            = ((m + 1 : ℕ) : ℝ) * ((r : ℝ) * (r : ℝ) ^ (q - 1)) := by ring
          _ = ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ q := by rw [← hrq_split]
          _ ≤ q * (r : ℝ) * ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) :=
              hden_lb_mul
          _ = (r : ℝ) * (q * ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1)) := by
              ring
      have hfinal := le_of_mul_le_mul_left hden_lb_mul' hr_pos
      linarith
    have hden_lb_pos : 0 < ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1) / q := by
      have := rpow_pos_of_pos hr_pos (q - 1)
      positivity
    have hstep1 :
        (OMA.S_mo_284336.normalizer r q) ^ (1 / p) /
            ∑ j ∈ Finset.range (m + 1), ((r - j : ℕ) : ℝ) ^ (q - 1) ≤
          (r : ℝ) ^ ((q + 1) / p) / (((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1) / q) := by
      refine div_le_div₀ (by positivity) hN1p_ub hden_lb_pos hden_lb
    have hstep2 :
        (r : ℝ) ^ ((q + 1) / p) / (((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (q - 1) / q) =
          q * (r : ℝ) ^ (1 / p) * (1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [← hrpow_div]
      field_simp [hq_pos.ne', hm1_pos.ne', (rpow_pos_of_pos hr_pos (q - 1)).ne']
    linarith
