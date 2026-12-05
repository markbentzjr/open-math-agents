import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R2.H2.R1.H1: a symmetric set E of at least
-- eta n ^ 2 ordered pairs on at most n vertices has a vertex set U whose induced pairs E' number at
-- least eta n ^ 2 / 2 and give every vertex of U at least eta n / 4 pairs. With theta = eta n / 4,
-- among the sets X of vertices whose removal keeps at least |E| - 2 theta |X| pairs, take one of
-- largest size and put U = V \ X; then |E'| >= |E| - 2 theta n >= eta n ^ 2 / 2. If some v in U had
-- fewer than theta pairs (v, w) in E', it would have as few pairs (w, v), by symmetry, so removing v
-- as well loses fewer than 2 theta pairs and X could grow.

namespace OMAStepE101MinDeg

open Finset

theorem mindeg {α : Type*} [DecidableEq α] (θ : ℝ) (hθ : 0 ≤ θ) (V : Finset α)
    (E : Finset (α × α)) (hEV : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (hsym : ∀ p q, (p, q) ∈ E → (q, p) ∈ E) :
    ∃ U ⊆ V, (E.card : ℝ) - 2 * θ * V.card ≤ (E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card ∧
      ∀ v ∈ U, θ ≤ (((E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).filter
        (fun e => e.1 = v)).card : ℝ) := by
  have h0 : (∅ : Finset α) ∈ V.powerset.filter (fun X => (E.card : ℝ) - 2 * θ * X.card ≤
      (E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).card) := by
    refine mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩
    have hE : E.filter (fun e => e.1 ∈ V \ ∅ ∧ e.2 ∈ V \ ∅) = E := by
      refine filter_true_of_mem ?_
      intro e he
      rw [sdiff_empty]
      exact hEV e he
    rw [hE, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXm, hmax⟩ := exists_max_image (V.powerset.filter (fun X =>
      (E.card : ℝ) - 2 * θ * X.card ≤ (E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).card))
      card ⟨∅, h0⟩
  obtain ⟨hXV, hXg⟩ := mem_filter.mp hXm
  rw [mem_powerset] at hXV
  refine ⟨V \ X, sdiff_subset, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hXV
    have := mul_le_mul_of_nonneg_left hXc (by linarith : (0 : ℝ) ≤ 2 * θ)
    linarith
  · intro v hv
    by_contra hlt
    push_neg at hlt
    obtain ⟨hvV, hvX⟩ := mem_sdiff.mp hv
    have hins : E.filter (fun e => e.1 ∈ V \ insert v X ∧ e.2 ∈ V \ insert v X) =
        (E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter
          (fun e => ¬ (e.1 = v ∨ e.2 = v)) := by
      ext e
      simp only [mem_filter, mem_sdiff, mem_insert]
      tauto
    have hsplit := card_filter_add_card_filter_not
      (s := E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)) (p := fun e => e.1 = v ∨ e.2 = v)
    have hor : ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter
        (fun e => e.1 = v ∨ e.2 = v)).card ≤
        ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter (fun e => e.1 = v)).card +
        ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter (fun e => e.2 = v)).card := by
      rw [filter_or]
      exact card_union_le _ _
    have hswap : ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter
        (fun e => e.2 = v)).card ≤
        ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter (fun e => e.1 = v)).card := by
      refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
      intro e he
      rw [mem_coe, mem_filter, mem_filter] at he
      rw [mem_coe, mem_filter, mem_filter]
      obtain ⟨⟨heE, h1, h2⟩, he2⟩ := he
      exact ⟨⟨hsym e.1 e.2 heE, h2, h1⟩, he2⟩
    have hgood' : insert v X ∈ V.powerset.filter (fun X => (E.card : ℝ) - 2 * θ * X.card ≤
        (E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).card) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvV hXV), ?_⟩
      rw [hins, card_insert_of_notMem hvX]
      have hsplitR : (((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter
          (fun e => e.1 = v ∨ e.2 = v)).card : ℝ) +
          ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter
            (fun e => ¬ (e.1 = v ∨ e.2 = v))).card =
          (E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).card := by exact_mod_cast hsplit
      have horR : (((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter
          (fun e => e.1 = v ∨ e.2 = v)).card : ℝ) ≤
          ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter (fun e => e.1 = v)).card +
          ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter (fun e => e.2 = v)).card := by
        exact_mod_cast hor
      have hswapR : (((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter
          (fun e => e.2 = v)).card : ℝ) ≤
          ((E.filter (fun e => e.1 ∈ V \ X ∧ e.2 ∈ V \ X)).filter (fun e => e.1 = v)).card := by
        exact_mod_cast hswap
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hvX] at hle
    omega

end OMAStepE101MinDeg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1.H1 := by
  intro η hη n V E hVn hEV hsym hE
  obtain ⟨U, hUV, hcard, hdeg⟩ := OMAStepE101MinDeg.mindeg (η / 4 * n) (by positivity) V E
    (fun e he => by
      have h := hEV he
      rw [Finset.mem_offDiag] at h
      exact ⟨h.1, h.2.1⟩) hsym
  refine ⟨U, hUV, ?_⟩
  dsimp only
  refine ⟨?_, fun v hv => hdeg v hv⟩
  have hVn' : (V.card : ℝ) ≤ n := by exact_mod_cast hVn
  have := mul_le_mul_of_nonneg_left hVn' (by positivity : (0 : ℝ) ≤ 2 * (η / 4 * n))
  nlinarith
