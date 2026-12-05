import OMAReductions.R_Erdos101_erdos_101_R13_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R13.H2.R2.H1: a rainbow 4-partition with large minimum degree. First, a pair
-- of subsets (V, W) of P gives the classes P \ (V u W), W \ V, V \ W and V n W; counting traces on the
-- four points of a line, 32 times the number of pairs that make it rainbow is 3 4^n, so averaging
-- gives a pair for which a set Q1 of at least 3/32 of the lines is rainbow. Then, among the X in P
-- whose lines W(X) (those of Q1 with all four points in X) satisfy
-- |W(X)| >= |Q1| - rho |P| (|P| - |X|), a smallest one has every point of X on at least rho |P|
-- lines of W(X), because a point on fewer lines could be deleted. With rho = 3 eta / 64 the classes
-- cut down to X and Q' = W(X) satisfy all the requirements.

namespace OMAStepE101Rainbow4

open Finset

variable {α : Type*} [DecidableEq α]

/-- Subsets of `s` with a prescribed trace on `B ⊆ s`. -/
theorem card_trace (s B U : Finset α) (hB : B ⊆ s) (hU : U ⊆ B) :
    (s.powerset.filter (fun V => V ∩ B = U)).card = 2 ^ (s.card - B.card) := by
  have h : (s.powerset.filter (fun V => V ∩ B = U)).card = (s \ B).powerset.card := by
    refine Finset.card_nbij' (fun V => V \ B) (fun W => W ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      exact Finset.sdiff_subset_sdiff hV.1 le_rfl
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) (hU.trans hB), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (Finset.mem_sdiff.mp (hW hx)).2
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hU hx⟩
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      show V \ B ∪ U = V
      rw [← hV.2, Finset.sdiff_union_inter]
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      show (W ∪ U) \ B = W
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact hx
        · exact absurd (hU hx) hxB
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hW hx)).2⟩
  rw [h, Finset.card_powerset, Finset.card_sdiff_of_subset hB]

/-- The number of `V ⊆ s` meeting the four-point set `B` in exactly two points. -/
theorem card_outer (s B : Finset α) (hB : B ⊆ s) (h4 : B.card = 4) :
    (s.powerset.filter (fun V => (V ∩ B).card = 2)).card = 6 * 2 ^ (s.card - 4) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun V => V ∩ B)
    (s := s.powerset.filter (fun V => (V ∩ B).card = 2)) (t := B.powersetCard 2)
    (fun V hV => by
      have hV' := Finset.mem_filter.mp (Finset.mem_coe.mp hV)
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hV'.2⟩))
  rw [hfib]
  have hc : ∀ U ∈ B.powersetCard 2,
      ((s.powerset.filter (fun V => (V ∩ B).card = 2)).filter (fun V => V ∩ B = U)).card =
        2 ^ (s.card - 4) := by
    intro U hU
    obtain ⟨hUB, hU2⟩ := Finset.mem_powersetCard.mp hU
    rw [Finset.filter_filter, ← h4, ← card_trace s B U hB hUB]
    congr 1
    refine Finset.filter_congr fun V _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h, hU2], h⟩
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, h4, smul_eq_mul]
  rfl

/-- For `V` meeting `B` in two points, the number of `W ⊆ s` meeting both halves in one point. -/
theorem card_inner (s B V : Finset α) (hB : B ⊆ s) (h4 : B.card = 4) (hV : (V ∩ B).card = 2) :
    (s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1)).card =
      4 * 2 ^ (s.card - 4) := by
  have hBV : (B \ V).card = 2 := by
    have : B \ V = B \ (V ∩ B) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, h4, hV]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun W => (W ∩ (V ∩ B), W ∩ (B \ V)))
    (s := s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1))
    (t := (V ∩ B).powersetCard 1 ×ˢ (B \ V).powersetCard 1)
    (fun W hW => by
      have hW' := Finset.mem_filter.mp (Finset.mem_coe.mp hW)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hW'.2.1⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hW'.2.2⟩⟩))
  rw [hfib]
  have hc : ∀ U ∈ (V ∩ B).powersetCard 1 ×ˢ (B \ V).powersetCard 1,
      ((s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1)).filter
        (fun W => (W ∩ (V ∩ B), W ∩ (B \ V)) = U)).card = 2 ^ (s.card - 4) := by
    intro U hU
    obtain ⟨hU1, hU2⟩ := Finset.mem_product.mp hU
    obtain ⟨hU1s, hU1c⟩ := Finset.mem_powersetCard.mp hU1
    obtain ⟨hU2s, hU2c⟩ := Finset.mem_powersetCard.mp hU2
    have hsub : U.1 ∪ U.2 ⊆ B := Finset.union_subset (hU1s.trans Finset.inter_subset_right)
      (hU2s.trans Finset.sdiff_subset)
    rw [Finset.filter_filter, ← h4, ← card_trace s B (U.1 ∪ U.2) hB hsub]
    congr 1
    refine Finset.filter_congr fun W _ => ?_
    constructor
    · rintro ⟨_, hWU⟩
      rw [← hWU]
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    · intro h
      have e1 : W ∩ (V ∩ B) = U.1 := by
        ext x
        constructor
        · intro hx
          have hxWB : x ∈ W ∩ B :=
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
              (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩
          rw [h] at hxWB
          rcases Finset.mem_union.mp hxWB with h1 | h2
          · exact h1
          · exact absurd (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
              (Finset.mem_sdiff.mp (hU2s h2)).2
        · intro hx
          have hxB := hU1s hx
          have hxWB : x ∈ W ∩ B := by rw [h]; exact Finset.mem_union_left _ hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxWB).1, hxB⟩
      have e2 : W ∩ (B \ V) = U.2 := by
        ext x
        constructor
        · intro hx
          have hxWB : x ∈ W ∩ B :=
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1⟩
          rw [h] at hxWB
          rcases Finset.mem_union.mp hxWB with h1 | h2
          · exact absurd (Finset.mem_inter.mp (hU1s h1)).1
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
          · exact h2
        · intro hx
          have hxB := hU2s hx
          have hxWB : x ∈ W ∩ B := by rw [h]; exact Finset.mem_union_right _ hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxWB).1, hxB⟩
      refine ⟨⟨by rw [e1, hU1c], by rw [e2, hU2c]⟩, ?_⟩
      rw [e1, e2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, hV, hBV, smul_eq_mul]
  rfl

/-- Thirty-two times the number of good pairs `(V, W)` for a four-point set is `3 * 4 ^ |s|`. -/
theorem card_good (s B : Finset α) (hB : B ⊆ s) (h4 : B.card = 4) :
    32 * ((s.powerset ×ˢ s.powerset).filter (fun VW : Finset α × Finset α =>
      (VW.1 ∩ B).card = 2 ∧ (VW.2 ∩ (VW.1 ∩ B)).card = 1 ∧ (VW.2 ∩ (B \ VW.1)).card = 1)).card =
      3 * 4 ^ s.card := by
  have hs4 : 4 ≤ s.card := h4 ▸ Finset.card_le_card hB
  have hsplit : ((s.powerset ×ˢ s.powerset).filter (fun VW : Finset α × Finset α =>
      (VW.1 ∩ B).card = 2 ∧ (VW.2 ∩ (VW.1 ∩ B)).card = 1 ∧ (VW.2 ∩ (B \ VW.1)).card = 1)).card =
      ∑ V ∈ s.powerset.filter (fun V => (V ∩ B).card = 2),
        (s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1)).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.card_filter]
    split_ifs with hV
    · refine Finset.sum_congr rfl fun W _ => ?_
      simp only [hV, true_and]
    · rw [Finset.sum_eq_zero]
      intro W _
      rw [if_neg]
      exact fun h => hV h.1
  rw [hsplit, Finset.sum_congr rfl (fun V hV => card_inner s B V hB h4 (Finset.mem_filter.mp hV).2),
    Finset.sum_const, card_outer s B hB h4, smul_eq_mul]
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 4 := ⟨s.card - 4, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_add, show (4 : ℕ) ^ m = 2 ^ m * 2 ^ m by
    rw [← mul_pow]; norm_num]
  ring

/-- A pair `(V, W)` making at least `3/32` of the lines rainbow. -/
theorem rainbow_pair (P Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) :
    ∃ V W : Finset (EuclideanSpace ℝ (Fin 2)), V ⊆ P ∧ W ⊆ P ∧ ∃ Q1 ⊆ Q,
      3 * Q.card ≤ 32 * Q1.card ∧ ∀ q ∈ Q1,
        ((P \ (V ∪ W)) ∩ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        ((W \ V) ∩ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        ((V \ W) ∩ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        ((V ∩ W) ∩ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 := by
  set B : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun q => P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) with hBdef
  set good : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) → Prop := fun VW q =>
    (VW.1 ∩ B q).card = 2 ∧ (VW.2 ∩ (VW.1 ∩ B q)).card = 1 ∧ (VW.2 ∩ (B q \ VW.1)).card = 1
    with hgood
  have hsum : ∑ VW ∈ P.powerset ×ˢ P.powerset, 32 * (Q.filter (fun q => good VW q)).card =
      ∑ VW ∈ P.powerset ×ˢ P.powerset, 3 * Q.card := by
    rw [← Finset.mul_sum]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_powerset]
    have hq : ∀ q ∈ Q, 32 * ∑ VW ∈ P.powerset ×ˢ P.powerset, (if good VW q then 1 else 0) =
        3 * 4 ^ P.card := by
      intro q hq
      rw [← Finset.card_filter]
      exact OMAStepE101Rainbow4.card_good P (B q) (Finset.filter_subset _ _) (hQ q hq)
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      show (4 : ℕ) ^ P.card = 2 ^ P.card * 2 ^ P.card by rw [← mul_pow]; norm_num]
    ring
  obtain ⟨VW, hVW, hle⟩ := Finset.exists_le_of_sum_le
    (Finset.Nonempty.product ⟨∅, Finset.empty_mem_powerset P⟩ ⟨∅, Finset.empty_mem_powerset P⟩)
    hsum.symm.le
  obtain ⟨hV, hW⟩ := Finset.mem_product.mp hVW
  have hVP : VW.1 ⊆ P := Finset.mem_powerset.mp hV
  have hWP : VW.2 ⊆ P := Finset.mem_powerset.mp hW
  set Q1 := Q.filter (fun q => good VW q) with hQ1
  have hQ1Q : Q1 ⊆ Q := Finset.filter_subset _ _
  have hU : ∀ u ∈ Q1, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4 :=
    fun u hu => hQ u (hQ1Q hu)
  have hfilt : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)), X ⊆ P →
      X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) = X ∩ B q := by
    intro X q hX
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, hBdef]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, hX hx, h⟩
    · rintro ⟨hx, -, h⟩
      exact ⟨hx, h⟩
  -- rainbow property of the lines of Q1 for the four classes
  have hrain : ∀ q ∈ Q1,
      ((P \ (VW.1 ∪ VW.2)) ∩ B q).card = 1 ∧ ((VW.2 \ VW.1) ∩ B q).card = 1 ∧
      ((VW.1 \ VW.2) ∩ B q).card = 1 ∧ ((VW.1 ∩ VW.2) ∩ B q).card = 1 := by
    intro q hq
    obtain ⟨hqQ, h2, h1a, h1b⟩ := Finset.mem_filter.mp hq
    have hB4 : (B q).card = 4 := hQ q hqQ
    have hBV : (B q \ VW.1).card = 2 := by
      have : B q \ VW.1 = B q \ (VW.1 ∩ B q) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, hB4, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : (P \ (VW.1 ∪ VW.2)) ∩ B q = (B q \ VW.1) \ (VW.2 ∩ (B q \ VW.1)) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hBdef, Finset.mem_filter]
        tauto
      rw [e, Finset.card_sdiff_of_subset Finset.inter_subset_right, hBV, h1b]
    · have e : (VW.2 \ VW.1) ∩ B q = VW.2 ∩ (B q \ VW.1) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [e, h1b]
    · have e : (VW.1 \ VW.2) ∩ B q = (VW.1 ∩ B q) \ (VW.2 ∩ (VW.1 ∩ B q)) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [e, Finset.card_sdiff_of_subset Finset.inter_subset_right, h2, h1a]
    · have e : (VW.1 ∩ VW.2) ∩ B q = VW.2 ∩ (VW.1 ∩ B q) := by
        ext x
        simp only [Finset.mem_inter]
        tauto
      rw [e, h1a]
  exact ⟨VW.1, VW.2, hVP, hWP, Q1, hQ1Q, hle, fun q hq => by simpa only [hBdef] using hrain q hq⟩

/-- A smallest admissible subset has large minimum degree. -/
theorem peel (P Q1 : Finset (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ)
    (hU : ∀ u ∈ Q1, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) :
    ∃ X ⊆ P, (Q1.card : ℝ) - ρ * P.card * (P.card - X.card) ≤
        ((Q1.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)).card : ℝ) ∧
      (∀ u ∈ Q1.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4),
        P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) ⊆ X) ∧
      ∀ p ∈ X, ρ * P.card ≤
        (((Q1.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
          (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card : ℝ) := by
  have hPfull : Q1.filter (fun u => (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) =
      Q1 := Finset.filter_true_of_mem hU
  set F := P.powerset.filter (fun X : Finset (EuclideanSpace ℝ (Fin 2)) =>
    (Q1.card : ℝ) - ρ * P.card * (P.card - X.card) ≤
      ((Q1.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)).card : ℝ))
    with hF
  have hPF : P ∈ F := by
    rw [hF]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset_self P, by rw [hPfull]; simp⟩
  obtain ⟨X, hXF, hXmin⟩ := Finset.exists_min_image F Finset.card ⟨P, hPF⟩
  rw [hF] at hXF
  obtain ⟨hXP, hXpot⟩ := Finset.mem_filter.mp hXF
  have hXP' : X ⊆ P := Finset.mem_powerset.mp hXP
  have hfilt_erase : ∀ p ∈ X, ∀ u ∈ Q1,
      ((X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4 ↔
        (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4 ∧
          ¬ (p 0 * u 0 + p 1 * u 1 = 1) := by
    intro p hp u huU
    by_cases hpu : p 0 * u 0 + p 1 * u 1 = 1
    · have hsub : (X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) ⊆
          (P.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).erase p := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqp, hqX⟩ := Finset.mem_erase.mp hq1
        exact Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hXP' hqX, hq2⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hXP' hp, hpu⟩), hU u huU] at h1
      constructor
      · intro h
        omega
      · intro h
        exact absurd hpu h.2
    · have heq : (X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) =
          X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hq⟩, h⟩
          exact ⟨hq, h⟩
        · rintro ⟨hq, h⟩
          exact ⟨⟨fun hqp => hpu (hqp ▸ h), hq⟩, h⟩
      rw [heq]
      exact ⟨fun h => ⟨h, hpu⟩, fun h => h.1⟩
  have hdeg : ∀ p ∈ X, ρ * P.card ≤
      (((Q1.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
        (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card : ℝ) := by
    intro p hp
    by_contra hlt
    push_neg at hlt
    have hW' : Q1.filter (fun u => ((X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4) =
        (Q1.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
          (fun u => ¬ (p 0 * u 0 + p 1 * u 1 = 1)) := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨huU, h4⟩
        exact ⟨⟨huU, ((hfilt_erase p hp u huU).mp h4).1⟩, ((hfilt_erase p hp u huU).mp h4).2⟩
      · rintro ⟨⟨huU, h4⟩, hpu⟩
        exact ⟨huU, (hfilt_erase p hp u huU).mpr ⟨h4, hpu⟩⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Q1.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4))
      (fun u => p 0 * u 0 + p 1 * u 1 = 1)
    have hmem : X.erase p ∈ F := by
      rw [hF]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p X).trans hXP'), ?_⟩
      rw [hW', Finset.card_erase_of_mem hp]
      have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨p, hp⟩
      have hcast : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by
        rw [Nat.cast_sub hX1, Nat.cast_one]
      rw [hcast]
      have hsplitR : (((Q1.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
          (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card : ℝ) +
          (((Q1.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
          (fun u => ¬ (p 0 * u 0 + p 1 * u 1 = 1))).card : ℝ) =
          ((Q1.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).card : ℝ) := by
        exact_mod_cast hsplit
      nlinarith
    have hle2 := hXmin (X.erase p) hmem
    rw [Finset.card_erase_of_mem hp] at hle2
    have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have hfull : ∀ u ∈ Q1.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4),
      P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) ⊆ X := by
    intro u hu
    obtain ⟨huQ1, h4⟩ := Finset.mem_filter.mp hu
    have hsub : X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) ⊆
        P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) := by
      intro x hx
      obtain ⟨hxX, hx1⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hXP' hxX, hx1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h4, hU u huQ1])
    rw [← heq]
    exact Finset.filter_subset _ _
  exact ⟨X, hXP', hXpot, hfull, hdeg⟩

end OMAStepE101Rainbow4

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R2.H1 := by
  intro η hη
  refine ⟨3 * η / 64, by positivity, fun P Q hQ hdense => ?_⟩
  obtain ⟨V, W, hVP, hWP, Q1, hQ1Q, hle, hrain⟩ := OMAStepE101Rainbow4.rainbow_pair P Q hQ
  have hU : ∀ u ∈ Q1, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4 :=
    fun u hu => hQ u (hQ1Q hu)
  obtain ⟨X, hXP', hXpot, hfull, hdeg⟩ := OMAStepE101Rainbow4.peel P Q1 (3 * η / 64) hU
  have hXle : (X.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hXP'
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hQ1low : (3 : ℝ) * Q.card ≤ 32 * Q1.card := by exact_mod_cast hle
  refine ⟨(P \ (V ∪ W)) ∩ X, (W \ V) ∩ X, (V \ W) ∩ X, (V ∩ W) ∩ X,
    Q1.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4),
    Finset.inter_subset_right.trans hXP', Finset.inter_subset_right.trans hXP',
    Finset.inter_subset_right.trans hXP', Finset.inter_subset_right.trans hXP',
    (Finset.filter_subset _ _).trans hQ1Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_inter]; tauto)
  · have e1 : 3 / 32 * (η * (P.card : ℝ) ^ 2) ≤ (Q1.card : ℝ) := by linarith
    have hρP : 0 ≤ 3 * η / 64 * (P.card : ℝ) := by positivity
    have h1 : 3 * η / 64 * (P.card : ℝ) * ((P.card : ℝ) - X.card) ≤
        3 * η / 64 * (P.card : ℝ) * P.card :=
      mul_le_mul_of_nonneg_left (by linarith) hρP
    have e2 : 3 * η / 64 * (P.card : ℝ) * ((P.card : ℝ) - X.card) ≤
        3 / 64 * (η * (P.card : ℝ) ^ 2) := by
      calc _ ≤ 3 * η / 64 * (P.card : ℝ) * P.card := h1
        _ = 3 / 64 * (η * (P.card : ℝ) ^ 2) := by ring
    have goal' : 3 / 64 * (η * (P.card : ℝ) ^ 2) ≤
        ((Q1.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)).card : ℝ) := by
      linarith
    calc 3 * η / 64 * (P.card : ℝ) ^ 2 = 3 / 64 * (η * (P.card : ℝ) ^ 2) := by ring
      _ ≤ _ := goal'
  · intro q hq
    have hBX := hfull q hq
    obtain ⟨r0, r1, r2, r3⟩ := hrain q (Finset.mem_filter.mp hq).1
    have key : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)), C ⊆ P →
        (C ∩ X).filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) =
          C ∩ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by
      intro C hC
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxC, _⟩, hx1⟩
        exact ⟨hxC, hC hxC, hx1⟩
      · rintro ⟨hxC, hxP, hx1⟩
        exact ⟨⟨hxC, hBX (Finset.mem_filter.mpr ⟨hxP, hx1⟩)⟩, hx1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [key _ Finset.sdiff_subset]
      exact r0
    · rw [key _ (Finset.sdiff_subset.trans hWP)]
      exact r1
    · rw [key _ (Finset.sdiff_subset.trans hVP)]
      exact r2
    · rw [key _ (Finset.inter_subset_left.trans hVP)]
      exact r3
  · intro p hp
    have hpX : p ∈ X := by
      simp only [Finset.mem_union, Finset.mem_inter] at hp
      rcases hp with ((h | h) | h) | h
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
    exact hdeg p hpX
