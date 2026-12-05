import OMAStatements.S_oeis_a002391
import Mathlib

open OMA.S_oeis_a002391 Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a002391.main := by
  have hid : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (T 3 k : ℝ) / k =
      (harmonic N : ℝ) - (harmonic (N / 3) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
      by_cases h : 3 ∣ N + 1
      · have h3 : (N + 1) / 3 = N / 3 + 1 := by omega
        rw [h3, harmonic_succ]
        have hc : ((N : ℝ) + 1) = 3 * (((N / 3 : ℕ) : ℝ) + 1) := by
          have : N + 1 = 3 * (N / 3 + 1) := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) + 1 := by positivity
        simp only [T, h, if_true]
        push_cast
        rw [hc]
        field_simp
        ring
      · have h3 : (N + 1) / 3 = N / 3 := by omega
        rw [h3]
        simp only [T, h, if_false]
        push_cast
        ring
  have hdiv : Tendsto (fun N : ℕ => N / 3) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => ⟨3 * b, fun n hn => by omega⟩)
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 := h1.comp hdiv
  have hratio : Tendsto (fun N : ℕ => (N : ℝ) / ((N / 3 : ℕ) : ℝ)) atTop (nhds 3) := by
    have hsm : Tendsto (fun N : ℕ => (2 : ℝ) / ((N / 3 : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 2).comp hdiv
    have hsq : Tendsto (fun N : ℕ => ((N % 3 : ℕ) : ℝ) / ((N / 3 : ℕ) : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) hsm
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : N % 3 ≤ 2 := by omega
      exact_mod_cast this
    have h3 := hsq.const_add 3
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hpos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 3)
    have hN' : (N : ℝ) = 3 * ((N / 3 : ℕ) : ℝ) + ((N % 3 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N 3).symm
    field_simp
    linarith
  have hlog : Tendsto (fun N : ℕ => Real.log N - Real.log ((N / 3 : ℕ) : ℝ)) atTop
      (nhds (Real.log 3)) := by
    have h4 := (Real.continuousAt_log (by norm_num : (3 : ℝ) ≠ 0)).tendsto.comp hratio
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hpos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 3)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp]
    rw [Real.log_div hNpos.ne' hpos.ne']
  have h5 := (h1.sub h2).add hlog
  rw [sub_self, zero_add] at h5
  refine h5.congr (fun N => ?_)
  rw [hid]
  simp only [Function.comp]
  ring
