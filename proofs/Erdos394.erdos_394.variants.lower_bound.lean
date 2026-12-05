import FormalConjectures.ErdosProblems.«394»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Chebyshev lower bound for the sum of `Erdos394.t 2`.
-/

-- Problem: Erdős Problem 394 — lower bound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/394.lean:112 (declaration Erdos394.erdos_394.variants.lower_bound)
-- Credit: @mbilenko03 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset Filter Asymptotics Nat Chebyshev

lemma t_two_prime {p : ℕ} (hp : p.Prime) : Erdos394.t 2 p = p - 1 := by
  have hlt : 1 < p := hp.one_lt
  refine Erdos394.t_eq_of (by omega) ?_ fun m hm hm0 => ?_ <;>
    simp only [prod_range_succ, prod_range_zero, one_mul, add_zero]
  · rw [Nat.sub_add_cancel hlt.le]
    exact dvd_mul_left _ _
  · have := mem_range.mp hm
    exact hp.not_dvd_mul (not_dvd_of_pos_of_lt hm0 (by omega)) (not_dvd_of_pos_of_lt (by omega) (by omega))

lemma sum_t_ge_primes (n : ℕ) :
    ∑ p ∈ primesLE n, ((p : ℝ) - 1) ≤ ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := by
  calc
    ∑ p ∈ primesLE n, ((p : ℝ) - 1) = ∑ p ∈ primesLE n, (Erdos394.t 2 p : ℝ) :=
      sum_congr rfl fun p hp => by
        rw [t_two_prime (mem_primesLE.mp hp).2, Nat.cast_sub (mem_primesLE.mp hp).2.one_lt.le, Nat.cast_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => by
        have hmem := mem_primesLE.mp hp
        have := hmem.2.two_le
        exact mem_Icc.mpr ⟨by omega, hmem.1⟩) fun _ _ _ => Nat.cast_nonneg _

lemma log_sqrt_eventually :
    ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ Real.log 2 / 16 * Real.sqrt (n : ℝ) := by
  have hε : 0 < Real.log 2 / 16 := by
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hr : 0 < (1 : ℝ) / 2 := by norm_num
  have hten : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbnd : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ Real.log 2 / 16 * ‖x ^ ((1 : ℝ) / 2)‖ :=
    (isLittleO_log_rpow_atTop hr).bound hε
  filter_upwards [hten.eventually hbnd, eventually_gt_atTop 1] with n hn hn1
  have hx : (1 : ℝ) < n := by exact_mod_cast hn1
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hx
  have hrpow : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, abs_of_pos hlogpos, Real.norm_eq_abs, abs_of_pos hrpow] at hn
  rw [← Real.sqrt_eq_rpow] at hn
  exact hn

set_option maxHeartbeats 2000000 in
lemma sum_ge_of_bounds {n : ℕ} (hn : 16 ≤ n)
    (hlog2 : Real.log (n : ℝ) ≤ Real.log 2 / 16 * Real.sqrt (n : ℝ)) :
    Real.log 2 / 64 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
      ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hA : Real.log 2 ≤ Real.log 2 / 8 * (n : ℝ) := by
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    nlinarith
  -- `log (n + 2) ≤ log 2 + log n`, and both terms are small against `n`.
  have hB : Real.log ((n : ℝ) + 2) ≤ Real.log 2 / 8 * (n : ℝ) := by
    have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log 2 + Real.log n := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hn1)) (by positivity : 0 ≤ Real.log 2 / 16)
    nlinarith
  have hC : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ Real.log 2 / 8 * (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hstep : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        2 * Real.sqrt (n : ℝ) * (Real.log 2 / 16 * Real.sqrt (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left hlog2
      positivity
    calc
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
          ≤ 2 * Real.sqrt (n : ℝ) * (Real.log 2 / 16 * Real.sqrt (n : ℝ)) := hstep
      _ = Real.log 2 / 8 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = Real.log 2 / 8 * (n : ℝ) := by rw [hsq]
  have herr : Real.log 2 + Real.log ((n : ℝ) + 2) +
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 3 / 8 * Real.log 2 * (n : ℝ) := by
    linarith [hA, hB, hC]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hge := theta_ge' (x := (n : ℝ)) hn1
  have hup := theta_le_log4_mul_x (x := (n : ℝ) / 16) (by positivity)
  have hrest : Real.log 2 / 2 * (n : ℝ) ≤
      ((n : ℝ) - 1) * Real.log 2 - Real.log ((n : ℝ) + 2) -
        2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) - Real.log 4 * ((n : ℝ) / 16) := by
    rw [hlog4]
    linarith
  have hgap : Real.log 2 / 2 * (n : ℝ) ≤ theta (n : ℝ) - theta ((n : ℝ) / 16) := by
    linarith
  let large := (primesLE n).filter (fun p => n < p * 16)
  have hsmall_set : (primesLE n).filter (fun p => ¬ n < p * 16) = primesLE (n / 16) := by
    ext p
    simp only [mem_filter, mem_primesLE, not_lt, Nat.le_div_iff_mul_le (by norm_num : 0 < 16)]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩
  have hlogeq : ∑ p ∈ large, Real.log (p : ℝ) =
      theta (n : ℝ) - theta ((n : ℝ) / 16) := by
    have hadd := sum_filter_add_sum_filter_not (primesLE n) (fun p => n < p * 16)
      (fun p => Real.log (p : ℝ))
    have hfloor : ⌊(n : ℝ) / 16⌋₊ = n / 16 := Nat.floor_div_eq_div n 16
    have hsmall : ∑ p ∈ primesLE (n / 16), Real.log (p : ℝ) = theta ((n : ℝ) / 16) := by
      simpa [hfloor] using (theta_eq_sum_primesLE ((n : ℝ) / 16)).symm
    have hall : ∑ p ∈ primesLE n, Real.log (p : ℝ) = theta (n : ℝ) :=
      (theta_eq_sum_primesLE_log n).symm
    rw [hsmall_set, hsmall, hall] at hadd
    linarith
  have hcard : theta (n : ℝ) - theta ((n : ℝ) / 16) ≤ (large.card : ℝ) * Real.log (n : ℝ) := by
    rw [← hlogeq, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    have hmem := mem_primesLE.mp (mem_filter.mp hp).1
    exact Real.log_le_log (by exact_mod_cast hmem.2.pos) (by exact_mod_cast hmem.1)
  have hcard' : (theta (n : ℝ) - theta ((n : ℝ) / 16)) / Real.log (n : ℝ) ≤ large.card :=
    (div_le_iff₀ hlogn).2 (by simpa [mul_comm] using hcard)
  have hsump : (n : ℝ) / 16 * (large.card : ℝ) ≤ ∑ p ∈ large, (p : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    have : (n : ℝ) ≤ (p : ℝ) * 16 := by exact_mod_cast (mem_filter.mp hp).2.le
    rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  have hhalf_pt : ∀ p ∈ large, (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by
    intro p hp
    have hp2 : 2 ≤ p := (mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hhalf : (∑ p ∈ large, (p : ℝ)) / 2 ≤ ∑ p ∈ large, ((p : ℝ) - 1) := by
    rw [sum_div]
    exact sum_le_sum hhalf_pt
  have hsublarge : ∑ p ∈ large, ((p : ℝ) - 1) ≤ ∑ p ∈ primesLE n, ((p : ℝ) - 1) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro p hp _
    have hp2 : 2 ≤ p := (mem_primesLE.mp hp).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hcoeff : Real.log 2 / 64 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) =
      (1 / 2) * ((n : ℝ) / 16) *
        ((Real.log 2 / 2) * (n : ℝ) / Real.log (n : ℝ)) := by
    field_simp
    ring
  have hposHalf : 0 ≤ (1 : ℝ) / 2 * ((n : ℝ) / 16) := by positivity
  calc
    Real.log 2 / 64 * ((n : ℝ) ^ 2 / Real.log (n : ℝ))
        = (1 / 2) * ((n : ℝ) / 16) *
            ((Real.log 2 / 2) * (n : ℝ) / Real.log (n : ℝ)) := hcoeff
    _ ≤ (1 / 2) * ((n : ℝ) / 16) *
          ((theta (n : ℝ) - theta ((n : ℝ) / 16)) / Real.log (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hposHalf
        exact div_le_div_of_nonneg_right hgap hlogn.le
    _ ≤ (1 / 2) * ((n : ℝ) / 16) * (large.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left hcard' hposHalf
    _ = (1 / 2) * ((n : ℝ) / 16 * (large.card : ℝ)) := by ring
    _ ≤ (1 / 2) * ∑ p ∈ large, (p : ℝ) := by
        apply mul_le_mul_of_nonneg_left hsump
        norm_num
    _ = (∑ p ∈ large, (p : ℝ)) / 2 := by ring
    _ ≤ ∑ p ∈ large, ((p : ℝ) - 1) := hhalf
    _ ≤ ∑ p ∈ primesLE n, ((p : ℝ) - 1) := hsublarge
    _ ≤ ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := sum_t_ge_primes n

lemma eventually_sum_ge :
    ∀ᶠ n : ℕ in atTop,
      Real.log 2 / 64 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
        ∑ k ∈ Icc 1 ⌊(n : ℝ)⌋₊, (Erdos394.t 2 k : ℝ) := by
  filter_upwards [log_sqrt_eventually, eventually_ge_atTop 16] with n h2 hn
  rw [Nat.floor_natCast]
  exact sum_ge_of_bounds hn h2

theorem OMA.solution : type_of% @Erdos394.erdos_394.variants.lower_bound := by
  refine IsBigO.of_bound (64 / Real.log 2) ?_
  filter_upwards [eventually_sum_ge, eventually_ge_atTop 3] with n hn hn3
  have hfloor : ⌊n⌋₊ = n := rfl
  simp only [Nat.floor_natCast, hfloor] at hn ⊢
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hleft : 0 ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := div_nonneg (sq_nonneg _) hlog.le
  have hright : 0 ≤ ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hleft, abs_of_nonneg hright]
  have hpos : 0 < Real.log 2 / 64 := by
    have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  rw [← mul_le_mul_iff_of_pos_left hpos]
  calc
    Real.log 2 / 64 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
        ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := hn
    _ = Real.log 2 / 64 * ((64 / Real.log 2) *
        ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ)) := by
      field_simp
