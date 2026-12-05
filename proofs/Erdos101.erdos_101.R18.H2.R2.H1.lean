import OMAReductions.R_Erdos101_erdos_101_R18_H2_R2
import Mathlib

/-! Dyadic degree-shell extraction for `Erdos101.erdos_101.R18.H2.R2.H1`. -/

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma dyadic_cover {D0 x : ℕ} :
    ∀ K : ℕ, D0 ≤ x → x < 2 ^ K * D0 →
      ∃ j ∈ Finset.range K, 2 ^ j * D0 ≤ x ∧ x < 2 ^ (j + 1) * D0
  | 0, h1, h2 => by simp at h2; omega
  | m + 1, h1, h2 => by
    by_cases h : x < 2 ^ m * D0
    · obtain ⟨j, hj, hlo, hhi⟩ := dyadic_cover m h1 h
      exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hlo, hhi⟩
    · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), by omega, h2⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R2.H1 := by
  intro η hη0 _
  let K : ℕ := Nat.ceil (1 / η) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  refine ⟨min (η / K) (η / 2), lt_min (div_pos hη0 hKreal) (by linarith), Nat.ceil (2 / η) + 1, ?_⟩
  intro n S_hi deg hN hScard hSdeg
  have hn2 : 2 ≤ η * (n : ℝ) := by
    have h1 : 2 / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / η) ≤ n))
    rw [mul_comm]
    exact (div_le_iff₀ hη0).mp h1
  have hn_pos : (0 : ℝ) < n := by nlinarith
  let D0 : ℕ := Nat.floor (η * (n : ℝ))
  have hD0_le : (D0 : ℝ) ≤ η * n := Nat.floor_le (by linarith)
  have hD0_ge : (η / 2) * n ≤ D0 := by
    have := Nat.sub_one_lt_floor (η * (n : ℝ))
    linarith
  have hpowK : (1 : ℝ) < (2 : ℝ) ^ K * η := by
    have h1 : 1 / η ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    exact (div_lt_iff₀ hη0).mp (lt_of_le_of_lt h1 h2)
  have htop : n < 3 * (2 ^ K * D0) := by
    have hr : (n : ℝ) < 3 * ((2 ^ K * D0 : ℕ) : ℝ) := by
      push_cast
      have h1 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have h2 : (3 / 2 : ℝ) * ((2 : ℝ) ^ K * η) * n ≤ 3 * ((2 : ℝ) ^ K * D0) := by nlinarith
      nlinarith
    exact_mod_cast hr
  let W : ℕ → Finset ℝ² := fun j => S_hi.filter (fun p => 2 ^ j * D0 ≤ deg p ∧ deg p < 2 ^ (j + 1) * D0)
  have hcov : S_hi ⊆ (Finset.range K).biUnion W := by
    intro p hp
    obtain ⟨hlo_r, hhi3⟩ := hSdeg p hp
    have hlo : D0 ≤ deg p := by exact_mod_cast hD0_le.trans hlo_r
    obtain ⟨j, hj, h1, h2⟩ := dyadic_cover K hlo (by omega)
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hp, h1, h2⟩⟩
  obtain ⟨j, hj, hmax⟩ := (Finset.range K).exists_max_image (fun i => (W i).card)
    ⟨0, Finset.mem_range.mpr hKpos⟩
  have hsum : S_hi.card ≤ K * (W j).card := by
    calc S_hi.card ≤ ((Finset.range K).biUnion W).card := Finset.card_le_card hcov
      _ ≤ ∑ i ∈ Finset.range K, (W i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range K, (W j).card := Finset.sum_le_sum fun i hi => hmax i hi
      _ = K * (W j).card := by simp
  have hWcard : min (η / K) (η / 2) * n ≤ (W j).card := by
    have h1 : η * n ≤ (K : ℝ) * (W j).card := hScard.trans (by exact_mod_cast hsum)
    have h2 : (η / K) * n ≤ (W j).card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hKreal]; linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le) h2
  have hDge : min (η / K) (η / 2) * n ≤ (2 ^ j * D0 : ℕ) := by
    have h1 : D0 ≤ 2 ^ j * D0 := Nat.le_mul_of_pos_left D0 (Nat.two_pow_pos j)
    have h2 : (η / 2) * n ≤ (2 ^ j * D0 : ℕ) := hD0_ge.trans (by exact_mod_cast h1)
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le) h2
  have hWne : (W j).Nonempty := by
    have hpos : (0 : ℝ) < (W j).card :=
      lt_of_lt_of_le (mul_pos (lt_min (div_pos hη0 hKreal) (by linarith)) hn_pos) hWcard
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨p0, hp0⟩ := hWne
  obtain ⟨hp0S, hp0lo, -⟩ := Finset.mem_filter.mp hp0
  have h3D : 3 * (2 ^ j * D0) ≤ n := by
    have := (hSdeg p0 hp0S).2
    omega
  refine ⟨W j, Finset.filter_subset _ _, 2 ^ j * D0, hWcard, hDge, h3D, fun p hp => ?_⟩
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hp
  exact ⟨h1, by rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc] at h2; exact h2⟩
