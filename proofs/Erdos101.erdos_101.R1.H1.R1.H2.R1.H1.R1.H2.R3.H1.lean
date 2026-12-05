import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3

/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H1.{R2, R3} H1 and H2
-/

namespace ScratchR1H1R1H2R1H1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma line_eq_of_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

private lemma line_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p ∈ L)).card)
  have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hTsub hx)).1
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    collinear_finset_of_subset_line fun x hx => (Finset.mem_filter.mp (hTsub hx)).2
  exact hnc (T : Set ℝ²) hTS T.finite_toSet (by rw [Set.ncard_coe_finset]; exact hTcard) hTcol

theorem r2_h1 :
    ∀ τ : ℝ, 0 < τ → ∃ N : ℕ,
      ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
      ∀ F : MvPolynomial (Fin 2) ℝ,
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
        ∀ p ∈ T, ∃ A' : Finset (AffineSubspace ℝ ℝ²), (τ / 2) * S.card ≤ A'.card ∧
          ∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card ∧
            (∀ x ∈ L, x ≠ p → x 0 ≠ p 0) := by
  intro τ hτ
  refine ⟨Nat.ceil (2 / τ) + 1, ?_⟩
  intro S T hN _ F hrich p hp
  obtain ⟨A, hAcard, hA⟩ := hrich p hp
  let V := A.filter (fun L => ∃ x ∈ L, x ≠ p ∧ x 0 = p 0)
  have hVcard : V.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro L1 hL1 L2 hL2
    obtain ⟨hL1A, x1, hx1L, hx1ne, hx10⟩ := Finset.mem_filter.mp hL1
    obtain ⟨hL2A, x2, hx2L, hx2ne, hx20⟩ := Finset.mem_filter.mp hL2
    have hL1eq : line[ℝ, p, x1] = L1 := line_eq_of_four_line (hA L1 hL1A).2.1 (hA L1 hL1A).1 hx1L hx1ne.symm
    have hL2eq : line[ℝ, p, x2] = L2 := line_eq_of_four_line (hA L2 hL2A).2.1 (hA L2 hL2A).1 hx2L hx2ne.symm
    have hdy1 : x1 1 - p 1 ≠ 0 := by
      intro h0
      apply hx1ne
      ext i
      fin_cases i
      · exact hx10
      · change x1 1 = p 1; linarith
    have hx2_eq : AffineMap.lineMap p x1 ((x2 1 - p 1) / (x1 1 - p 1)) = x2 := by
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        change ((x2 1 - p 1) / (x1 1 - p 1)) * (x1 0 - p 0) + p 0 = x2 0
        rw [hx10, hx20]; ring
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        change ((x2 1 - p 1) / (x1 1 - p 1)) * (x1 1 - p 1) + p 1 = x2 1
        field_simp [hdy1]; ring
    have hx2_in : x2 ∈ line[ℝ, p, x1] := hx2_eq ▸ AffineMap.lineMap_mem_affineSpan_pair _ p x1
    have hx2L1 : x2 ∈ L1 := by rwa [← hL1eq]
    have h21 : line[ℝ, p, x2] = L1 := line_eq_of_four_line (hA L1 hL1A).2.1 (hA L1 hL1A).1 hx2L1 hx2ne.symm
    exact h21.symm.trans hL2eq
  let A' := A.filter (fun L => ¬ ∃ x ∈ L, x ≠ p ∧ x 0 = p 0)
  have hpart : V.card + A'.card = A.card := Finset.card_filter_add_card_filter_not _
  have hSge : 2 / τ ≤ (S.card : ℝ) := by
    have h1 : 2 / τ ≤ (Nat.ceil (2 / τ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / τ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / τ) ≤ S.card)
    linarith
  have h1le : (1 : ℝ) ≤ (τ / 2) * (S.card : ℝ) := by
    have := (div_le_iff₀ hτ).mp hSge
    linarith
  have hpartR : (V.card : ℝ) + (A'.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hpart
  have hV1 : (V.card : ℝ) ≤ 1 := by exact_mod_cast hVcard
  refine ⟨A', by linarith, ?_⟩
  intro L hL
  obtain ⟨hLA, hnv⟩ := Finset.mem_filter.mp hL
  obtain ⟨hpL, h4, h2⟩ := hA L hLA
  exact ⟨hpL, h4, h2, fun x hxL hne h0 => hnv ⟨x, hxL, hne, h0⟩⟩

theorem r2_h2 :
    ∀ δ : ℝ, 0 < δ →
      ∀ S : Finset ℝ², ∀ F : MvPolynomial (Fin 2) ℝ,
        ∀ p : ℝ², eval (fun i => p i) F ≠ 0 →
        ∀ A' : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ A'.card →
          (∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
          2 * δ * S.card ≤ (S.filter (fun x => eval (fun i => x i) F = 0)).card := by
  intro δ _ S F p hpF A' hAcard hA
  let Z := S.filter (fun x => eval (fun i => x i) F = 0)
  let f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)
  have hdisj : (A' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint f := by
    intro L1 hL1 L2 hL2 hne
    change Disjoint (f L1) (f L2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, hxL1, hxF⟩ := Finset.mem_filter.mp hx1
    obtain ⟨_, hxL2, _⟩ := Finset.mem_filter.mp hx2
    have hxp : x ≠ p := fun h => hpF (h ▸ hxF)
    have h1 : line[ℝ, p, x] = L1 := line_eq_of_four_line (hA L1 hL1).2.1 (hA L1 hL1).1 hxL1 hxp.symm
    have h2 : line[ℝ, p, x] = L2 := line_eq_of_four_line (hA L2 hL2).2.1 (hA L2 hL2).1 hxL2 hxp.symm
    exact hne (h1.symm.trans h2)
  have hsub : A'.biUnion f ⊆ Z := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxS, _, hxF⟩ := Finset.mem_filter.mp hxL
    exact Finset.mem_filter.mpr ⟨hxS, hxF⟩
  have hnat : 2 * A'.card ≤ Z.card := by
    calc 2 * A'.card = ∑ _L ∈ A', 2 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A', (f L).card := Finset.sum_le_sum fun L hL => (hA L hL).2.2
      _ = (A'.biUnion f).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Z.card := Finset.card_le_card hsub
  have hnatR : (2 : ℝ) * (A'.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hnat
  linarith

theorem r3_h1 :
    ∀ τ : ℝ, 0 < τ →
      ∀ S T : Finset ℝ², T ⊆ S →
      ∀ F : MvPolynomial (Fin 2) ℝ,
        τ * S.card ≤ T.card →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
        ∃ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),
          τ ^ 2 * (S.card : ℝ) ^ 2 ≤ I.card ∧
          ∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card := by
  intro τ hτ S T _ F hT hrich
  let fib : ℝ² → Finset (ℝ² × AffineSubspace ℝ ℝ²) := fun p =>
    if hp : p ∈ T then (Classical.choose (hrich p hp)).image (fun L => (p, L)) else ∅
  let I := T.biUnion fib
  have hdisj : (T : Set ℝ²).PairwiseDisjoint fib := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint (fib p1) (fib p2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [fib, dif_pos (Finset.mem_coe.mp hp1), dif_pos (Finset.mem_coe.mp hp2), Finset.mem_image] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1
    obtain ⟨_, _, hEq⟩ := he2
    exact hne (Prod.mk.inj hEq).1.symm
  have hcard : I.card = ∑ p ∈ T, (fib p).card := Finset.card_biUnion hdisj
  have hsum : τ ^ 2 * (S.card : ℝ) ^ 2 ≤ (I.card : ℝ) := by
    have h1 : ∑ p ∈ T, τ * (S.card : ℝ) ≤ ∑ p ∈ T, ((fib p).card : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [fib, dif_pos hp]
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      exact (Classical.choose_spec (hrich p hp)).1
    have h2 : ∑ p ∈ T, τ * (S.card : ℝ) = (T.card : ℝ) * (τ * (S.card : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (I.card : ℝ) = ∑ p ∈ T, ((fib p).card : ℝ) := by exact_mod_cast hcard
    have hS0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hmul : (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) ≤ (T.card : ℝ) * (τ * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hT (mul_nonneg hτ.le hS0)
    linarith [show (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) = τ ^ 2 * (S.card : ℝ) ^ 2 by ring]
  refine ⟨I, hsum, ?_⟩
  intro e he
  obtain ⟨p, hp, hefib⟩ := Finset.mem_biUnion.mp he
  simp only [fib, dif_pos hp, Finset.mem_image] at hefib
  obtain ⟨L, hLA, rfl⟩ := hefib
  have hspec := (Classical.choose_spec (hrich p hp)).2 L hLA
  exact ⟨hp, hspec.1, hspec.2.1, hspec.2.2⟩

theorem r3_h2 :
    ∀ δ : ℝ, 0 < δ →
      ∀ S T : Finset ℝ², T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ,
      ∀ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),
        δ * (S.card : ℝ) ^ 2 ≤ I.card →
        (∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card) →
        ∃ Lset : Finset (AffineSubspace ℝ ℝ²),
          (δ / 4) * (S.card : ℝ) ^ 2 ≤ Lset.card ∧
          ∀ L ∈ Lset, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card ∧
            ∃ p ∈ T, p ∈ L := by
  intro δ _ S T hTS hnc F I hIcard hI
  let Lset := I.image Prod.snd
  have hfib : I.card = ∑ L ∈ Lset, (I.filter (fun e => e.2 = L)).card :=
    Finset.card_eq_sum_card_fiberwise fun e he => Finset.mem_image_of_mem Prod.snd he
  have hle4 : ∀ L ∈ Lset, (I.filter (fun e => e.2 = L)).card ≤ 4 := by
    intro L hL
    obtain ⟨e0, he0I, rfl⟩ := Finset.mem_image.mp hL
    have h4L : e0.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hI e0 he0I).2.2.1
    let F0 := I.filter (fun e => e.2 = e0.2)
    have hmap : F0.image Prod.fst ⊆ S.filter (fun p => p ∈ e0.2) := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heI, heL⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hTS (hI e heI).1, heL ▸ (hI e heI).2.1⟩
    have hinj : Set.InjOn Prod.fst (F0 : Set (ℝ² × AffineSubspace ℝ ℝ²)) := by
      intro a ha b hb hab
      obtain ⟨_, haL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨_, hbL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      exact Prod.ext hab (haL.trans hbL.symm)
    calc F0.card
        = (F0.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.filter (fun p => p ∈ e0.2)).card := Finset.card_le_card hmap
      _ ≤ 4 := line_card_le_four hnc h4L
  have hnat : I.card ≤ 4 * Lset.card := by
    calc I.card = ∑ L ∈ Lset, (I.filter (fun e => e.2 = L)).card := hfib
      _ ≤ ∑ _L ∈ Lset, 4 := Finset.sum_le_sum hle4
      _ = 4 * Lset.card := by simp [mul_comm]
  have hnatR : (I.card : ℝ) ≤ 4 * (Lset.card : ℝ) := by exact_mod_cast hnat
  refine ⟨Lset, by linarith, ?_⟩
  intro L hL
  obtain ⟨e, heI, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨heT, hepL, h4, h2⟩ := hI e heI
  exact ⟨h4, h2, e.1, heT, hepL⟩

end ScratchR1H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3.H1 := ScratchR1H1R1H2R1H1.r3_h1
