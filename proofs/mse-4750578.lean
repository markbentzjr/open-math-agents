import OMAStatements.S_mse_4750578
import Mathlib

/-!
MSE 4750578. Put `Δ_i = a_{i+1} - a_i = f_i / g(a_i) ≥ 0`. As `g` is monotone,
`g(a_i) Δ_i ≤ ∫_{a_i}^{a_{i+1}} g ≤ g(a_{i+1}) Δ_i`; the left side is `f_i`, and the right side is
`f_i + Δ_i (g(a_{i+1}) - g(a_i)) ≤ f_i + H (g(a_{i+1}) - g(a_i))`. Summing over `i < N` (adjacent
intervals) and telescoping gives both bounds.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mse_4750578.main := by
  intro a f g hg hpos hf hrec N H hH
  have hstep : ∀ i, a i ≤ a (i + 1) := by
    intro i
    rw [hrec i]
    have := div_nonneg (hf i) (hpos (a i)).le
    linarith
  have hint : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v => hg.intervalIntegrable
  have hlow : ∀ i, f i ≤ ∫ x in a i..a (i + 1), g x := by
    intro i
    have h1 : ∫ x in a i..a (i + 1), g (a i) ≤ ∫ x in a i..a (i + 1), g x :=
      intervalIntegral.integral_mono_on (hstep i) intervalIntegrable_const (hint _ _)
        (fun x hx => hg hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hne : g (a i) ≠ 0 := (hpos (a i)).ne'
    have e : (a (i + 1) - a i) * g (a i) = f i := by rw [hrec i]; field_simp; ring
    linarith
  have hupp : ∀ i < N, ∫ x in a i..a (i + 1), g x ≤ f i + H * (g (a (i + 1)) - g (a i)) := by
    intro i hi
    have h1 : ∫ x in a i..a (i + 1), g x ≤ ∫ x in a i..a (i + 1), g (a (i + 1)) :=
      intervalIntegral.integral_mono_on (hstep i) (hint _ _) intervalIntegrable_const
        (fun x hx => hg hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hne : g (a i) ≠ 0 := (hpos (a i)).ne'
    have hd : a (i + 1) - a i = f i / g (a i) := by rw [hrec i]; ring
    have e : (a (i + 1) - a i) * g (a (i + 1)) =
        f i + (a (i + 1) - a i) * (g (a (i + 1)) - g (a i)) := by
      rw [hd]; field_simp; ring
    have hmono : 0 ≤ g (a (i + 1)) - g (a i) := sub_nonneg.mpr (hg (hstep i))
    have hle : (a (i + 1) - a i) * (g (a (i + 1)) - g (a i)) ≤ H * (g (a (i + 1)) - g (a i)) :=
      mul_le_mul_of_nonneg_right (hH i hi) hmono
    linarith
  have hsum : ∑ i ∈ Finset.range N, ∫ x in a i..a (i + 1), g x = ∫ x in a 0..a N, g x :=
    intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint _ _)
  constructor
  · rw [← hsum]
    exact Finset.sum_le_sum (fun i _ => hlow i)
  · rw [← hsum]
    calc ∑ i ∈ Finset.range N, ∫ x in a i..a (i + 1), g x
        ≤ ∑ i ∈ Finset.range N, (f i + H * (g (a (i + 1)) - g (a i))) :=
          Finset.sum_le_sum (fun i hi => hupp i (Finset.mem_range.mp hi))
      _ = (∑ i ∈ Finset.range N, f i) + H * (g (a N) - g (a 0)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_range_sub (fun i => g (a i))]
