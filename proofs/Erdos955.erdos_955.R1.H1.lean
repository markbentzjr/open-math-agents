import OMAReductions.R_Erdos955_erdos_955_R1
import Mathlib

-- Step Erdos955.erdos_955.R1.H1: hypothesis H1 of reduction Erdos955.erdos_955.R1
-- Credit: @ehsanmok

open Filter

open scoped Classical in
theorem OMA.pd (B : Set ℕ) (N : ℕ) :
    B.partialDensity Set.univ N = (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N := by
  have h1 : (B ∩ Set.univ) ∩ Set.Iio N = (((Finset.range N).filter (fun n => n ∈ B) : Finset ℕ) : Set ℕ) := by
    ext x; simp [and_comm]
  have h2 : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  show (((B ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / (((Set.univ : Set ℕ) ∩ Set.Iio N).ncard : ℝ) = _
  rw [h2, h1, Set.ncard_coe_finset]

open scoped Classical in
theorem OMA.key (B : Set ℕ) :
    B.HasDensity 0 ↔ ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        m * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by
  constructor
  · intro h m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h' : Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0) := h
    have hev := h'.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / m by positivity))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    rw [OMA.pd] at hle
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_div_iff₀ hNR hmR] at hle
    have : ((m * ((Finset.range N).filter (fun n => n ∈ B)).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    show Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmR : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hmR
    obtain ⟨N₀, hN₀⟩ := h m hm1
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [OMA.pd, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle' : (m : ℝ) * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by exact_mod_cast hle
    have h1m : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hmR]
      rw [div_lt_iff₀ hε] at hm
      linarith
    calc (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N ≤ 1 / m := by
          rw [div_le_div_iff₀ hNR hmR]; linarith
      _ < ε := h1m

theorem OMA.s_eq (x : ℕ) : Erdos955.s x = ∑ d ∈ x.properDivisors, d := by
  unfold Erdos955.s
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos955_erdos_955_R1.H1 := by
  intro h A hA
  rw [OMA.key]
  have h2 := h A ((OMA.key A).mp hA)
  simpa only [Set.mem_setOf_eq, OMA.s_eq] using h2
