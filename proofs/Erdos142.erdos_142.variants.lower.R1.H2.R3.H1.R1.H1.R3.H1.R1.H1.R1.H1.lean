import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R1
-- Credit: @futurum-dev

/-! Popular sum. The |A|^2 pairs of A x A have sums in [2, 2N], so some sum s has at least |A|^2 / (2N) pairs.
At least half of them have y <= x, and on those the difference x - y determines the pair. D is the set of
these differences. -/

namespace OMA142Ps

lemma half_diff (F : Finset (ℕ × ℕ)) (s : ℕ) (hF : ∀ q ∈ F, q.1 + q.2 = s ∧ q.swap ∈ F) :
    ∃ D : Finset ℕ, F.card ≤ 2 * D.card ∧ ∀ d ∈ D, ∃ q ∈ F, q.2 + d = q.1 := by
  classical
  have hcov : F ⊆ F.filter (fun q => q.2 ≤ q.1) ∪ (F.filter (fun q => q.2 ≤ q.1)).image Prod.swap := by
    intro q hq
    by_cases h : q.2 ≤ q.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q.swap, ?_, Prod.swap_swap q⟩)
      refine Finset.mem_filter.mpr ⟨(hF q hq).2, ?_⟩
      show q.1 ≤ q.2
      omega
  have hhalf : F.card ≤ 2 * (F.filter (fun q => q.2 ≤ q.1)).card := by
    calc F.card ≤ (F.filter (fun q => q.2 ≤ q.1) ∪ (F.filter (fun q => q.2 ≤ q.1)).image Prod.swap).card :=
          Finset.card_le_card hcov
      _ ≤ (F.filter (fun q => q.2 ≤ q.1)).card + ((F.filter (fun q => q.2 ≤ q.1)).image Prod.swap).card :=
          Finset.card_union_le _ _
      _ ≤ (F.filter (fun q => q.2 ≤ q.1)).card + (F.filter (fun q => q.2 ≤ q.1)).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * (F.filter (fun q => q.2 ≤ q.1)).card := by ring
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 - q.2)
      ((F.filter (fun q => q.2 ≤ q.1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' he
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    have e1 : q.1 + q.2 = s := (hF q h1.1).1
    have e2 : q'.1 + q'.2 = s := (hF q' h2.1).1
    have l1 : q.2 ≤ q.1 := h1.2
    have l2 : q'.2 ≤ q'.1 := h2.2
    have he' : q.1 - q.2 = q'.1 - q'.2 := he
    exact Prod.ext (by omega) (by omega)
  refine ⟨(F.filter (fun q => q.2 ≤ q.1)).image (fun q : ℕ × ℕ => q.1 - q.2), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    exact hhalf
  · intro d hd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
    have h1 := Finset.mem_filter.mp hq
    have l1 : q.2 ≤ q.1 := h1.2
    refine ⟨q, h1.1, ?_⟩
    show q.2 + (q.1 - q.2) = q.1
    omega

end OMA142Ps

open OMA142Ps in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1.H1 := by
  classical
  intro N A hN hA
  have ht : (Finset.Icc 2 (2 * N)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.Icc 2 (2 * N))
    (fun b => ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 + q.2 = b)).card) ht
  have hmaps : ∀ q ∈ A ×ˢ A, q.1 + q.2 ∈ Finset.Icc 2 (2 * N) := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    have a1 := Finset.mem_Icc.mp (hA h1)
    have a2 := Finset.mem_Icc.mp (hA h2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : (A ×ˢ A).card = ∑ b ∈ Finset.Icc 2 (2 * N),
      ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 + q.2 = b)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle := Finset.sum_le_card_nsmul (Finset.Icc 2 (2 * N))
    (fun b => ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 + q.2 = b)).card)
    ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 + q.2 = s)).card hmax
  rw [smul_eq_mul] at hle
  have hbound : (A ×ˢ A).card ≤ (Finset.Icc 2 (2 * N)).card *
      ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 + q.2 = s)).card := by
    rw [hsum]
    exact hle
  obtain ⟨D, hD, hDm⟩ := half_diff ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 + q.2 = s)) s (by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq1
    have e : q.1 + q.2 = s := hq2
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ?_⟩⟩
    show q.2 + q.1 = s
    omega)
  refine ⟨s, D, ?_, ?_⟩
  · have hc : (A ×ˢ A).card = A.card ^ 2 := by rw [Finset.card_product]; ring
    have ht' : (Finset.Icc 2 (2 * N)).card ≤ 2 * N := by rw [Nat.card_Icc]; omega
    calc A.card ^ 2 = (A ×ˢ A).card := hc.symm
      _ ≤ (Finset.Icc 2 (2 * N)).card * ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 + q.2 = s)).card := hbound
      _ ≤ (2 * N) * (2 * D.card) := Nat.mul_le_mul ht' hD
      _ = 4 * N * D.card := by ring
  · intro d hd
    obtain ⟨q, hq, hqd⟩ := hDm d hd
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq1
    exact ⟨q.1, h1, q.2, h2, hq2, hqd⟩
