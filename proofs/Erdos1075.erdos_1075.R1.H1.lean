import OMAReductions.R_Erdos1075_erdos_1075_R1
import Mathlib

-- READY step Erdos1075.erdos_1075.R1.H1 | PR 77592 | by LB1 (claude-code, claude-opus-5-5)

open Filter

namespace LB1e1075

theorem real_step (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hkε : 1 / (k : ℝ) ≤ ε) (n r Hc : ℕ) (hr : 1 ≤ r)
    (h : (1 + ε) * ((n : ℝ) / r) ^ r ≤ (Hc : ℝ)) : (k + 1) * n ^ r ≤ k * r ^ r * Hc := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 + 1 / (k : ℝ)) * ((n : ℝ) / r) ^ r ≤ Hc :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h
  rw [div_pow] at h1
  have key : ((k : ℝ) + 1) * (n : ℝ) ^ r =
      (1 + 1 / (k : ℝ)) * ((n : ℝ) ^ r / (r : ℝ) ^ r) * (k * (r : ℝ) ^ r) := by
    field_simp <;> ring
  have h2 : ((k : ℝ) + 1) * (n : ℝ) ^ r ≤ k * (r : ℝ) ^ r * Hc := by
    rw [key]
    calc (1 + 1 / (k : ℝ)) * ((n : ℝ) ^ r / (r : ℝ) ^ r) * (k * (r : ℝ) ^ r)
        ≤ (Hc : ℝ) * (k * (r : ℝ) ^ r) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k * (r : ℝ) ^ r * Hc := by ring
  exact_mod_cast h2

theorem c_step (q r M cnt : ℕ) (hq : 1 ≤ q) (hr : 1 ≤ r) (h : (q + 1) * M ^ r ≤ q * r ^ r * cnt) :
    (1 + 1 / (q : ℝ)) * (r : ℝ)⁻¹ ^ r * (M : ℝ) ^ r ≤ cnt := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hrr : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  have h' : ((q : ℝ) + 1) * (M : ℝ) ^ r ≤ q * (r : ℝ) ^ r * cnt := by exact_mod_cast h
  have key : (1 + 1 / (q : ℝ)) * (r : ℝ)⁻¹ ^ r * (M : ℝ) ^ r =
      ((q : ℝ) + 1) * (M : ℝ) ^ r / (q * (r : ℝ) ^ r) := by
    rw [inv_pow]
    field_simp <;> ring
  rw [key, div_le_iff₀ (by positivity)]
  linarith

end LB1e1075

theorem OMA.solution : OMA.R_Erdos1075_erdos_1075_R1.H1 := by
  intro h r hr
  obtain ⟨q, M0, hq, hP⟩ := h r hr
  have hr1 : 1 ≤ r := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨(1 + 1 / (q : ℝ)) * (r : ℝ)⁻¹ ^ r, ?_, ?_⟩
  · have h1 : (0 : ℝ) < (r : ℝ)⁻¹ ^ r := by
      have : (0 : ℝ) < r := by exact_mod_cast hr1
      positivity
    have h2 : (0 : ℝ) < 1 / (q : ℝ) := by positivity
    nlinarith
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hkpos
    omega
  have hkε : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkpos]
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨U, hTU⟩ : ∃ U : ℕ → ℕ,
      ∀ M (hM : M0 ≤ M), Classical.choose (hP k hk1 M hM) ≤ U M := by
    refine ⟨fun M => ∑ j ∈ Finset.range (M + 1),
      (if hj : M0 ≤ j then Classical.choose (hP k hk1 j hj) else 0), fun M hM => ?_⟩
    have := Finset.single_le_sum
      (f := fun j => if hj : M0 ≤ j then Classical.choose (hP k hk1 j hj) else 0)
      (fun j _ => Nat.zero_le _) (Finset.self_mem_range_succ M)
    simp only [dif_pos hM] at this
    exact this
  refine ⟨fun n => M0 + Nat.findGreatest (fun j => U (M0 + j) ≤ n) n, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨max B (U (M0 + B)), fun n hn => ?_⟩
    have := Nat.le_findGreatest (P := fun j => U (M0 + j) ≤ n)
      (le_of_max_le_left hn) (le_of_max_le_right hn)
    show B ≤ M0 + Nat.findGreatest (fun j => U (M0 + j) ≤ n) n
    omega
  · rw [Filter.eventually_atTop]
    refine ⟨U M0, fun n hn H hH hHc => ?_⟩
    have hspec : U (M0 + Nat.findGreatest (fun j => U (M0 + j) ≤ n) n) ≤ n :=
      Nat.findGreatest_spec (P := fun j => U (M0 + j) ≤ n) (Nat.zero_le n) (by simpa using hn)
    have hle := Nat.le_add_right M0 (Nat.findGreatest (fun j => U (M0 + j) ≤ n) n)
    have hT := hTU _ hle
    obtain ⟨S, hS, hcnt⟩ := Classical.choose_spec (hP k hk1 _ hle) n (le_trans hT hspec) H hH
      (LB1e1075.real_step k hk1 ε hkε n r H.card hr1 hHc)
    refine ⟨S, hS, ?_⟩
    exact LB1e1075.c_step q r S.card _ hq hr1 (by rw [hS]; exact hcnt)
