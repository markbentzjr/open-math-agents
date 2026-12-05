import OMAStatements.S_mo_394327
import Mathlib

open Matrix OMA.S_mo_394327

private def P : Fin 12 → ℕ × ℕ :=
  ![(7161211920, 606009997416205), (5560470432, 414636283906171), (4232596896, 275366030218914),
    (5643462528, 423953737793517), (6846847920, 566547101946549), (3989033136, 251942518194656),
    (6843751200, 566162785096438), (5238124320, 379108657624190), (3926868660, 246076172910280),
    (2697243120, 140081292743122), (2697243120, 140081292743122), (2579971680, 131045589313276)]

private def N : Fin 12 → ℕ × ℕ :=
  ![(5728969536, 433625455765473), (7054328160, 592493360638390), (4170352824, 269314166395140),
    (7054328160, 592493360638390), (5318710848, 387890881866656), (4108108752, 263307298881727),
    (5394486240, 396209728064155), (6743107800, 553719928311349), (3869957520, 240746120144883),
    (2737500480, 143229114186333), (2619062160, 134035151306296), (2617912440, 133946902552682)]

private noncomputable def A (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i =>
    let x : ℝ := i.1 + 1
    ![1, (x + 65) ^ t, ((x + 65) * (x + 64)) ^ t, ((x + 65) * (x + 64) * (x + 1)) ^ t]

private noncomputable def D (t : ℝ) : ℝ :=
  (∑ i, ((P i).1 : ℝ) ^ t) - ∑ i, ((N i).1 : ℝ) ^ t

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394327.main) := fun h => by
  have hrp {n : ℕ} : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hP : ∀ i, (P i).1 ^ 3 ≤ (P i).2 ^ 2 := by decide
  have hN : ∀ i, (N i).2 ^ 2 ≤ (N i).1 ^ 3 := by decide
  have hsum : (∑ i, (P i).2) < ∑ i, (N i).2 := by decide
  have hD32 : D (3 / 2) < 0 := by
    have u : ∑ i, ((P i).1 : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ i, ((P i).2 : ℝ) := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (Real.rpow_nonneg (by positivity) _) (by positivity)).mp (by rw [hrp]; exact_mod_cast hP i)
    have l : ∑ i, ((N i).2 : ℝ) ≤ ∑ i, ((N i).1 : ℝ) ^ (3 / 2 : ℝ) := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (by positivity) (Real.rpow_nonneg (by positivity) _)).mp (by rw [hrp]; exact_mod_cast hN i)
    have hs : (∑ i, ((P i).2 : ℝ)) < ∑ i, ((N i).2 : ℝ) := by exact_mod_cast hsum
    unfold D; linarith
  have hD1 : 0 < D 1 := by
    have : (∑ i, (N i).1) + 12 = ∑ i, (P i).1 := by decide
    have hr : (∑ i, ((N i).1 : ℝ)) + 12 = ∑ i, ((P i).1 : ℝ) := by exact_mod_cast this
    simp only [D, Real.rpow_one]; linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (f := D) (a := 1) (b := 3 / 2) (by norm_num)
    ((continuous_finset_sum _ fun i _ => Real.continuous_const_rpow (Nat.cast_ne_zero.mpr ((by decide : ∀ i, (P i).1 ≠ 0) i))).sub
      (continuous_finset_sum _ fun i _ => Real.continuous_const_rpow (Nat.cast_ne_zero.mpr ((by decide : ∀ i, (N i).1 ≠ 0) i)))).continuousOn
    ⟨hD32, hD1⟩
  have hdet : (A t).det = D t := by
    rw [det_succ_row_zero]
    simp [det_fin_three, A, D, P, N, Fin.succAbove, Fin.sum_univ_succ]
    ring_nf; simp (disch := positivity) only [← Real.mul_rpow]; norm_num; ring
  obtain ⟨c, hc, hz⟩ := (exists_mulVec_eq_zero_iff (M := A t)).2 (hdet.trans he)
  have h4 := (h 65 64 1 (.inr (by decide)) t ht.1 c hc).2 {1, 2, 3, 4} fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine ⟨by omega, ?_⟩
    have hi := congrFun hz ⟨x - 1, by omega⟩
    rcases hx with rfl | rfl | rfl | rfl <;>
      · simp [mulVec, dotProduct, Fin.sum_univ_four, A, f] at hi ⊢
        convert hi using 1
        simp (disch := positivity) only [mul_assoc, ← Real.mul_rpow]; norm_num; ring
  simp at h4
