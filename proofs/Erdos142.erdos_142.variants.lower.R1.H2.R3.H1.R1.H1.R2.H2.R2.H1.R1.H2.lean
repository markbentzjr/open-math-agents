import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1.H2 := by
  classical
  intro S m p f ψ z t ht hsum hz hlt
  by_contra hcon
  push_neg at hcon
  set F : Option (Fin m) → ℝ := fun c => ∑ x ∈ S.filter (fun x => p x = c), f x with hF
  set n : Option (Fin m) → ℕ := fun c => (S.filter (fun x => p x = c)).card with hn
  have hFsum : F none + ∑ i : Fin m, F (some i) = 0 := by
    rw [← Fintype.sum_option, ← hsum]
    exact Finset.sum_fiberwise S p f
  have hnsum : ((n none : ℝ)) + ∑ i : Fin m, (n (some i) : ℝ) = S.card := by
    rw [← Fintype.sum_option (f := fun c => (n c : ℝ))]
    have := Finset.card_eq_sum_card_fiberwise (s := S) (t := (univ : Finset (Option (Fin m))))
      (f := p) (fun x _ => mem_univ _)
    rw [this]
    push_cast
    rfl
  have hB : ∑ x ∈ S, (f x : ℂ) * z (p x) = ∑ c : Option (Fin m), (F c : ℂ) * z c := by
    rw [← Finset.sum_fiberwise S p (fun x => (f x : ℂ) * z (p x))]
    refine sum_congr rfl fun c _ => ?_
    rw [hF]
    simp only
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  have hBn : ‖∑ x ∈ S, (f x : ℂ) * z (p x)‖ ≤ |F none| + ∑ i : Fin m, |F (some i)| := by
    rw [hB, ← Fintype.sum_option (f := fun c => |F c|)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz c)
  have hD : ‖∑ x ∈ S, (f x : ℂ) * ψ x‖ ≤ ‖∑ x ∈ S, (f x : ℂ) * z (p x)‖ +
      ∑ x ∈ S, |f x| * ‖ψ x - z (p x)‖ := by
    have e : ∑ x ∈ S, (f x : ℂ) * ψ x = ∑ x ∈ S, (f x : ℂ) * z (p x) +
        ∑ x ∈ S, (f x : ℂ) * (ψ x - z (p x)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have habs : ∑ i : Fin m, |F (some i)| ≤
      ∑ i : Fin m, (2 * t * (n (some i) : ℝ) - F (some i)) := by
    refine sum_le_sum fun i _ => ?_
    have h1 := hcon i
    have h2 : 0 ≤ t * (n (some i) : ℝ) := mul_nonneg ht (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith
  rw [sum_sub_distrib, ← mul_sum] at habs
  have hn0 : (0 : ℝ) ≤ n none := Nat.cast_nonneg _
  have h3 : 2 * t * ∑ i : Fin m, (n (some i) : ℝ) ≤ 2 * t * S.card := by
    have : ∑ i : Fin m, (n (some i) : ℝ) ≤ S.card := by linarith
    nlinarith
  have h4 := le_abs_self (F none)
  have h5 : F none = ∑ x ∈ S.filter (fun x => p x = none), f x := rfl
  rw [← h5] at hlt
  linarith
