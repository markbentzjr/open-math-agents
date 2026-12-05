import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H1

open EuclideanGeometry
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

private lemma od_lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_pair_bound (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, od_card_P (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (od_line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

private lemma od_lineSum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card := by
  rw [Finset.sum_congr rfl (fun L hL => od_card_P (hA L hL)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma od_incidence (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  constructor
  · rw [← od_lineSum S A hA]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  · intro p hp
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have hF3 : ∀ L ∈ A.filter (fun L => p ∈ L), (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hpm : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
      dsimp only [F]
      rw [Finset.card_erase_of_mem hpm, od_card_P (hA L hLA)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (od_line_eq_of_two (hA L1 h1.1) (hA L2 h2.1) (Ne.symm hqp) h1.2
        (Finset.mem_filter.mp hq1').2 h2.2 (Finset.mem_filter.mp hq2').2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion F ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hq').1⟩
    have hbi : ((A.filter (fun L => p ∈ L)).biUnion F).card =
        3 * (A.filter (fun L => p ∈ L)).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF3, Finset.sum_const, smul_eq_mul,
        mul_comm]
    calc 3 * (A.filter (fun L => p ∈ L)).card
        = ((A.filter (fun L => p ∈ L)).biUnion F).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

private lemma od_lines_finset (S : Finset ℝ²) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (A : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
  refine ⟨((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²)), ?_⟩
  ext L
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  · intro h
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (od_lines_subset_image 4 S h), h⟩)

private lemma od_t4_pair (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * U.card - U.card := by
  obtain ⟨A, hA⟩ := od_lines_finset U
  rw [← hA, Set.ncard_coe_finset]
  exact od_pair_bound U A (fun L hL => by rw [← hA]; exact Finset.mem_coe.mpr hL)

private lemma od_t4_le_sq (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  have h := od_t4_pair S
  have h2 : S.card * S.card - S.card ≤ S.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
  omega

private lemma od_apex (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)) (hU : 0 < U.card)
    (hΔ : Δ ⊆ U.powersetCard 3) :
    ∃ v ∈ U, 3 * Δ.card ≤ U.card * (Δ.filter (fun s => v ∈ s)).card := by
  have hsum : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
    have h1 : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
        ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have h2 : ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card = ∑ _s ∈ Δ, 3 := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsU, hs3⟩ := Finset.mem_powersetCard.mp (hΔ hs)
      have : U.filter (fun v => v ∈ s) = s := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsU h, h⟩⟩
      rw [this, hs3]
    rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hno
  push_neg at hno
  have hne : U.Nonempty := Finset.card_pos.mp hU
  have hlt : ∑ v ∈ U, U.card * (Δ.filter (fun s => v ∈ s)).card < ∑ _v ∈ U, 3 * Δ.card :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

theorem leaf : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H1
  intro μ hμ
  refine ⟨μ ^ 4 / 2, by positivity, ⌈4 / μ ^ 4⌉₊, ?_⟩
  intro X _ hN E hE
  classical
  let C : X × X → Finset X := fun q => Finset.univ.filter (fun b => (q.1, b) ∈ E ∧ (q.2, b) ∈ E)
  let M : X → Finset X := fun b => Finset.univ.filter (fun a => (a, b) ∈ E)
  have h1 : E.card = ∑ b, (M b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.card_nbij' Prod.fst (fun a => (a, b))
    · intro p hp
      obtain ⟨hpE, hpb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [← hpb]
      exact hpE
    · intro a ha
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨this, rfl⟩)
    · intro p hp
      obtain ⟨_, hpb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      exact Prod.ext rfl hpb.symm
    · intro a _
      rfl
  let Tr : Finset (X × X × X) :=
    Finset.univ.filter (fun t => (t.1, t.2.2) ∈ E ∧ (t.2.1, t.2.2) ∈ E)
  have h2a : Tr.card = ∑ q : X × X, (C q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (t.1, t.2.1)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.card_nbij' (fun t => t.2.2) (fun b => (q.1, q.2, b))
    · intro t ht
      obtain ⟨htT, htq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp htT
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
      · rw [← htq]; exact h1
      · rw [← htq]; exact h2
    · intro b hb
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    · intro t ht
      obtain ⟨_, htq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      rw [← htq]
    · intro b _
      rfl
  have h2b : Tr.card = ∑ b, (M b).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro b _
    rw [sq, ← Finset.card_product]
    apply Finset.card_nbij' (fun t => (t.1, t.2.1)) (fun q => (q.1, q.2, b))
    · intro t ht
      obtain ⟨htT, htb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp htT
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← htb]; exact h1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← htb]; exact h2
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq1).2,
          (Finset.mem_filter.mp hq2).2⟩, rfl⟩)
    · intro t ht
      obtain ⟨_, htb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      rw [← htb]
    · intro q _
      rfl
  -- the C4 lower bound by explicit construction
  let D : Finset (X × X) := Finset.univ.filter (fun q : X × X => q.1 ≠ q.2)
  have h3 : ∑ q ∈ D, ((C q).card * (C q).card - (C q).card) ≤
      ((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card := by
    have hsub : D.biUnion (fun q => (C q).offDiag.image (fun bb => ((q.1, bb.1), (q.2, bb.2)))) ⊆
        (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
          (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E) := by
      intro p hp
      obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨bb, hbb, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hb1, hb2, hne⟩ := Finset.mem_offDiag.mp hbb
      obtain ⟨_, e11, e21⟩ := Finset.mem_filter.mp hb1
      obtain ⟨_, e12, e22⟩ := Finset.mem_filter.mp hb2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e11, e22⟩,
        (Finset.mem_filter.mp hq).2, hne, e12, e21⟩
    have hdisj : (D : Set (X × X)).PairwiseDisjoint
        (fun q => (C q).offDiag.image (fun bb => ((q.1, bb.1), (q.2, bb.2)))) := by
      intro q _ q' _ hqq
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨bb, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨bb', _, h⟩ := Finset.mem_image.mp hp'
      apply hqq
      have e1 := congrArg (fun p : (X × X) × (X × X) => p.1.1) h
      have e2 := congrArg (fun p : (X × X) × (X × X) => p.2.1) h
      exact Prod.ext e1.symm e2.symm
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hc
    refine le_trans (le_of_eq ?_) hc
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.card_image_of_injective, Finset.offDiag_card]
    intro bb bb' h
    have e1 := congrArg (fun p : (X × X) × (X × X) => p.1.2) h
    have e2 := congrArg (fun p : (X × X) × (X × X) => p.2.2) h
    exact Prod.ext e1 e2
  -- real arithmetic
  have hcle : ∀ q, (C q).card ≤ Fintype.card X := fun q => Finset.card_le_univ _
  set n : ℕ := Fintype.card X with hn
  have hnR : (4 / μ ^ 4 : ℝ) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hμ4 : 0 < μ ^ 4 := by positivity
  have hn4 : 4 ≤ μ ^ 4 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hnR hμ4.le
    rwa [mul_div_cancel₀ _ hμ4.ne'] at this
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    push_neg at h
    nlinarith
  -- Cauchy–Schwarz twice
  have cs1 : ((∑ b, ((M b).card : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ b, ((M b).card : ℝ) ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun b => ((M b).card : ℝ))
    rwa [Finset.card_univ] at this
  have cs2 : ((∑ q : X × X, ((C q).card : ℝ)) ^ 2 ≤
      ((n : ℝ) * n) * ∑ q : X × X, ((C q).card : ℝ) ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (X × X)))
      (f := fun q => ((C q).card : ℝ))
    rw [Finset.card_univ, Fintype.card_prod] at this
    exact_mod_cast this
  have hE1 : (E.card : ℝ) = ∑ b, ((M b).card : ℝ) := by exact_mod_cast h1
  have hE2 : (∑ q : X × X, ((C q).card : ℝ)) = ∑ b, ((M b).card : ℝ) ^ 2 := by
    have := h2a.symm.trans h2b
    exact_mod_cast this
  set S1 := ∑ b, ((M b).card : ℝ) ^ 2
  set S2 := ∑ q : X × X, ((C q).card : ℝ) ^ 2
  have hEn : μ * (n : ℝ) ^ 2 ≤ ∑ b, ((M b).card : ℝ) := by rw [← hE1]; exact hE
  have hS1 : μ ^ 2 * (n : ℝ) ^ 3 ≤ S1 := by
    have hsq : (μ * (n : ℝ) ^ 2) ^ 2 ≤ (∑ b, ((M b).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEn 2
    have : (n : ℝ) * (μ ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * S1 := by nlinarith
    exact le_of_mul_le_mul_left this hnpos
  have hS2 : μ ^ 4 * (n : ℝ) ^ 4 ≤ S2 := by
    have hsq : (μ ^ 2 * (n : ℝ) ^ 3) ^ 2 ≤ (∑ q : X × X, ((C q).card : ℝ)) ^ 2 := by
      rw [hE2]; exact pow_le_pow_left₀ (by positivity) hS1 2
    have : ((n : ℝ) * n) * (μ ^ 4 * (n : ℝ) ^ 4) ≤ ((n : ℝ) * n) * S2 := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  -- error terms
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (X × X))
    (fun q : X × X => q.1 ≠ q.2) (fun q => ((C q).card : ℝ) ^ 2)
  have hdiag : ∑ q ∈ (Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2),
      ((C q).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have hcard : ((Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2)).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset X).card := by
            apply Finset.card_le_card_of_injOn Prod.fst
            · intro q _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
            · intro q hq q' hq' h
              have a := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
              have a' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
              push_neg at a a'
              exact Prod.ext h (by rw [← a, ← a', h])
        _ = n := Finset.card_univ
    calc _ ≤ ∑ q ∈ (Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2),
          (n : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro q _
          have := hcle q
          have h0 : ((C q).card : ℝ) ≤ n := by exact_mod_cast this
          exact pow_le_pow_left₀ (by positivity) h0 2
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (((Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2)).card : ℝ) ≤ n := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hlin : ∑ q ∈ D, ((C q).card : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc _ ≤ ∑ q ∈ D, (n : ℝ) := by
          apply Finset.sum_le_sum
          intro q _
          exact_mod_cast hcle q
      _ ≤ ∑ q : X × X, (n : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _; positivity
      _ = (n : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          push_cast; ring
  have h3R : ∑ q ∈ D, (((C q).card : ℝ) ^ 2 - (C q).card) ≤
      (((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ) := by
    have := h3
    have hc : ((∑ q ∈ D, ((C q).card * (C q).card - (C q).card) : ℕ) : ℝ) ≤
      (((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ) := by exact_mod_cast this
    refine le_trans (le_of_eq ?_) hc
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, sq]
  rw [Finset.sum_sub_distrib] at h3R
  have hD : ∑ q ∈ D, ((C q).card : ℝ) ^ 2 =
      ∑ q ∈ (Finset.univ : Finset (X × X)).filter (fun q : X × X => q.1 ≠ q.2),
        ((C q).card : ℝ) ^ 2 := rfl
  have hfin : μ ^ 4 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 ≤
      (((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ) := by
    linarith
  have hgap : μ ^ 4 / 2 * (n : ℝ) ^ 4 ≤ μ ^ 4 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 := by
    have h3pos : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hn4 h3pos]
  linarith

end ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H1 := ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H1.leaf
