import OMAStatements.S_oeis_a283680
import Mathlib

open Filter Asymptotics

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283680.main) := by
  rintro ⟨c, hc, h⟩
  have he : 0 < 1 + OMA.S_oeis_a283680.eta := by
    have h1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have h3 : Real.log (Real.log 2) < 0 :=
      Real.log_neg (by linarith) (by linarith)
    have h4 : (1 + Real.log (Real.log 2)) / Real.log 2 < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    unfold OMA.S_oeis_a283680.eta
    linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have h1 := (isLittleO_log_rpow_rpow_atTop ((3 : ℝ) / 2) he).comp_tendsto hlog
  have h3 := h1.tendsto_div_nhds_zero.const_mul c
  rw [mul_zero] at h3
  have h2 : (fun n : ℕ => c * (Real.log (Real.log n) ^ ((3 : ℝ) / 2) /
      Real.log n ^ (1 + OMA.S_oeis_a283680.eta))) =o[atTop] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 h3
  have hv : (fun n : ℕ => c * (n : ℝ) * Real.log (Real.log n) ^ ((3 : ℝ) / 2) /
      Real.log n ^ (1 + OMA.S_oeis_a283680.eta)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    ((isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO h2).congr
      (fun n => by ring) (fun n => mul_one _)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < c * (n : ℝ) * Real.log (Real.log n) ^ ((3 : ℝ) / 2) /
      Real.log n ^ (1 + OMA.S_oeis_a283680.eta) := by
    filter_upwards [hlog.eventually_gt_atTop 0, hll.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with n hl hl2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (mul_pos (mul_pos hc hn') (Real.rpow_pos_of_pos hl2 _))
      (Real.rpow_pos_of_pos hl _)
  by_cases hf : (setOf OMA.S_oeis_a283680.P).Finite
  · have key : ∃ N : ℕ, ∀ k, N ≤ k → Nat.nth OMA.S_oeis_a283680.P k = 0 :=
      ⟨_, fun k hk => Nat.nth_of_card_le hf hk⟩
    obtain ⟨N, hN⟩ := key
    have h0 : (fun n : ℕ => (OMA.S_oeis_a283680.a n : ℝ)) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (N + 1)] with n hn
      have hz : OMA.S_oeis_a283680.a n = 0 := by
        unfold OMA.S_oeis_a283680.a
        exact hN (n - 1) (by omega)
      rw [hz, Nat.cast_zero]
    have h4 := isBigO_zero_right_iff.1 (h.isBigO_symm.trans_eventuallyEq h0)
    obtain ⟨n, h5, h6⟩ := (h4.and hpos).exists
    exact (ne_of_gt h6) h5
  · have hinf : (setOf OMA.S_oeis_a283680.P).Infinite := hf
    have hge : ∀ k, k ≤ Nat.nth OMA.S_oeis_a283680.P k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : Nat.nth OMA.S_oeis_a283680.P k < Nat.nth OMA.S_oeis_a283680.P (k + 1) :=
          Nat.nth_strictMono hinf (Nat.lt_succ_self k)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
    have h4 := (h.isBigO.trans_isLittleO hv).def (c := 1 / 2) (by norm_num)
    obtain ⟨n, h5, h6⟩ := (h4.and (eventually_ge_atTop 3)).exists
    simp only [Real.norm_natCast] at h5
    have h7 : n ≤ OMA.S_oeis_a283680.a n + 1 := by
      have := hge (n - 1)
      unfold OMA.S_oeis_a283680.a
      omega
    have h8 : (n : ℝ) ≤ (OMA.S_oeis_a283680.a n : ℝ) + 1 := by exact_mod_cast h7
    have h9 : (3 : ℝ) ≤ n := by exact_mod_cast h6
    linarith
