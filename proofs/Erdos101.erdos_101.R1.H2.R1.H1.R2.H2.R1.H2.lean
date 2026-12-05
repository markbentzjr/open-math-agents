import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

/-! Excision bound `80 * |B| * |S|^2` for Erdős Problem 101 `R1.H2.R1.H1.R2.H2.R1.H2`. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem line_card_le_four (S : Finset ℝ²) (hNC : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨U, hUs, hUn⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hNC (U : Set ℝ²) (Finset.coe_subset.mpr (hUs.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by rw [Set.ncard_coe_finset]; exact hUn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hUs hp)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩

theorem endpoint_tuple_bound (S B : Finset ℝ²) (hNC : NonCollinearFor 5 (S : Set ℝ²)) :
    ((B ×ˢ (S ×ˢ S)).biUnion (fun bac =>
      (S.filter (fun z => z ∈ line[ℝ, bac.2.1, bac.1])).biUnion (fun z =>
        (S.filter (fun d => d ∈ line[ℝ, z, bac.2.2])).image
          (fun d => (bac.1, bac.2.1, bac.2.2, d))))).card ≤
      16 * B.card * S.card ^ 2 := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ bac ∈ B ×ˢ (S ×ˢ S),
        ((S.filter (fun z => z ∈ line[ℝ, bac.2.1, bac.1])).biUnion (fun z =>
          (S.filter (fun d => d ∈ line[ℝ, z, bac.2.2])).image
            (fun d => (bac.1, bac.2.1, bac.2.2, d)))).card
      ≤ ∑ bac ∈ B ×ˢ (S ×ˢ S), 16 := by
          refine Finset.sum_le_sum ?_
          intro bac _
          refine Finset.card_biUnion_le.trans ?_
          calc
            ∑ z ∈ S.filter (fun z => z ∈ line[ℝ, bac.2.1, bac.1]),
                ((S.filter (fun d => d ∈ line[ℝ, z, bac.2.2])).image
                  (fun d => (bac.1, bac.2.1, bac.2.2, d))).card
              ≤ ∑ _z ∈ S.filter (fun z => z ∈ line[ℝ, bac.2.1, bac.1]), 4 := by
                  refine Finset.sum_le_sum ?_
                  intro z _
                  exact Finset.card_image_le.trans (line_card_le_four S hNC z bac.2.2)
            _ = (S.filter (fun z => z ∈ line[ℝ, bac.2.1, bac.1])).card * 4 := by
                  rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 (line_card_le_four S hNC bac.2.1 bac.1)
            _ = 16 := by norm_num
    _ = (B ×ˢ (S ×ˢ S)).card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 16 * B.card * S.card ^ 2 := by
          rw [Finset.card_product, Finset.card_product]; ring

theorem center_tuple_bound (S B : Finset ℝ²) (hNC : NonCollinearFor 5 (S : Set ℝ²)) :
    ((B ×ˢ (S ×ˢ S)).biUnion (fun zvv =>
      ((S.filter (fun u1 => u1 ∈ line[ℝ, zvv.1, zvv.2.1])) ×ˢ
        (S.filter (fun u2 => u2 ∈ line[ℝ, zvv.1, zvv.2.2]))).image
        (fun uu => ((zvv.2.1, zvv.2.2), (uu.1, uu.2))))).card ≤
      16 * B.card * S.card ^ 2 := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ zvv ∈ B ×ˢ (S ×ˢ S),
        (((S.filter (fun u1 => u1 ∈ line[ℝ, zvv.1, zvv.2.1])) ×ˢ
          (S.filter (fun u2 => u2 ∈ line[ℝ, zvv.1, zvv.2.2]))).image
          (fun uu => ((zvv.2.1, zvv.2.2), (uu.1, uu.2)))).card
      ≤ ∑ _zvv ∈ B ×ˢ (S ×ˢ S), 16 := by
          refine Finset.sum_le_sum ?_
          intro zvv _
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul
            (line_card_le_four S hNC zvv.1 zvv.2.1)
            (line_card_le_four S hNC zvv.1 zvv.2.2)
    _ = (B ×ˢ (S ×ˢ S)).card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 16 * B.card * S.card ^ 2 := by
          rw [Finset.card_product, Finset.card_product]; ring

theorem other_on_line {u v z : ℝ²} (hz : z ∈ line[ℝ, u, v]) (hzv : z ≠ v) :
    u ∈ line[ℝ, z, v] := by
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hz (right_mem_affineSpan_pair ℝ u v) hzv]
  exact left_mem_affineSpan_pair ℝ u v

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H2]
  intro S B hNC hBS Good hGood
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  let S' := S \ B
  let Good' := Good.filter (fun v => v.1 ∈ S' ∧ v.2 ∈ S')
  let All := (Good ×ˢ (S ×ˢ S)).filter (fun vu => Q S vu.2 vu.1)
  let Kept := (Good' ×ˢ (S' ×ˢ S')).filter (fun vu => Q S' vu.2 vu.1)
  have hLHS : ∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card = All.card := by
    simp_rw [Finset.card_filter]
    rw [← Finset.sum_product']
    exact (Finset.card_filter _ _).symm
  have hRHS : ∑ v ∈ Good', ((S' ×ˢ S').filter (fun u => Q S' u v)).card = Kept.card := by
    simp_rw [Finset.card_filter]
    rw [← Finset.sum_product']
    exact (Finset.card_filter _ _).symm
  have hKept_sub : Kept ⊆ All := by
    intro vu hvu
    obtain ⟨hmem, z, hzS', hrest⟩ := Finset.mem_filter.mp hvu
    obtain ⟨hv', hu'⟩ := Finset.mem_product.mp hmem
    obtain ⟨hvG, _⟩ := Finset.mem_filter.mp hv'
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu'
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvG, ?_⟩, z, Finset.sdiff_subset hzS', hrest⟩
    exact Finset.mem_product.mpr ⟨Finset.sdiff_subset hu1, Finset.sdiff_subset hu2⟩
  let F1 := (B ×ˢ (S ×ˢ S)).biUnion (fun bac =>
    (S.filter (fun z => z ∈ line[ℝ, bac.2.1, bac.1])).biUnion (fun z =>
      (S.filter (fun d => d ∈ line[ℝ, z, bac.2.2])).image
        (fun d => (bac.1, bac.2.1, bac.2.2, d))))
  let F2 := (B ×ˢ (S ×ˢ S)).biUnion (fun zvv =>
    ((S.filter (fun u1 => u1 ∈ line[ℝ, zvv.1, zvv.2.1])) ×ˢ
      (S.filter (fun u2 => u2 ∈ line[ℝ, zvv.1, zvv.2.2]))).image
      (fun uu => ((zvv.2.1, zvv.2.2), (uu.1, uu.2))))
  let m1 : ℝ² × ℝ² × ℝ² × ℝ² → (ℝ² × ℝ²) × (ℝ² × ℝ²) := fun t => ((t.1, t.2.2.1), (t.2.1, t.2.2.2))
  let m2 : ℝ² × ℝ² × ℝ² × ℝ² → (ℝ² × ℝ²) × (ℝ² × ℝ²) := fun t => ((t.2.2.1, t.1), (t.2.2.2, t.2.1))
  let m3 : ℝ² × ℝ² × ℝ² × ℝ² → (ℝ² × ℝ²) × (ℝ² × ℝ²) := fun t => ((t.2.1, t.2.2.2), (t.1, t.2.2.1))
  let m4 : ℝ² × ℝ² × ℝ² × ℝ² → (ℝ² × ℝ²) × (ℝ² × ℝ²) := fun t => ((t.2.2.2, t.2.1), (t.2.2.1, t.1))
  have hmemF1 : ∀ {b a c z d : ℝ²}, b ∈ B → a ∈ S → c ∈ S → z ∈ S → d ∈ S →
      z ∈ line[ℝ, a, b] → d ∈ line[ℝ, z, c] → (b, a, c, d) ∈ F1 := by
    intro b a c z d hb ha hc hz hd hzab hdzc
    refine Finset.mem_biUnion.mpr ⟨(b, a, c), Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨ha, hc⟩⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzab⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hdzc⟩, rfl⟩
  have hcov : All \ Kept ⊆ F1.image m1 ∪ F1.image m2 ∪ F1.image m3 ∪ F1.image m4 ∪ F2 := by
    intro vu hvu
    rcases vu with ⟨⟨v1, v2⟩, ⟨u1, u2⟩⟩
    obtain ⟨hAll, hnKept⟩ := Finset.mem_sdiff.mp hvu
    obtain ⟨hmem, z, hzS, huv1, huv2, hzu1, hzv1, hzu2, hzv2, hLne, hzL1, hzL2⟩ :=
      Finset.mem_filter.mp hAll
    obtain ⟨hvG, huSS⟩ := Finset.mem_product.mp hmem
    obtain ⟨hv1S, hv2S⟩ := Finset.mem_product.mp (hGood hvG)
    obtain ⟨hu1S, hu2S⟩ := Finset.mem_product.mp huSS
    have hzL1' : z ∈ line[ℝ, v1, u1] := by simpa [Set.pair_comm] using hzL1
    have hzL2' : z ∈ line[ℝ, v2, u2] := by simpa [Set.pair_comm] using hzL2
    by_cases hv1B : v1 ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v1, u1, v2, u2),
          hmemF1 hv1B hu1S hv2S hzS hu2S hzL1 (other_on_line hzL2 hzv2), rfl⟩))))
    · by_cases hv2B : v2 ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v2, u2, v1, u1),
            hmemF1 hv2B hu2S hv1S hzS hu1S hzL2 (other_on_line hzL1 hzv1), rfl⟩))))
      · by_cases hu1B : u1 ∈ B
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u1, v1, u2, v2),
              hmemF1 hu1B hv1S hu2S hzS hv2S hzL1' (other_on_line hzL2' hzu2), rfl⟩)))
        · by_cases hu2B : u2 ∈ B
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(u2, v2, u1, v1),
                hmemF1 hu2B hv2S hu1S hzS hv1S hzL2' (other_on_line hzL1' hzu1), rfl⟩))
          · have hzB : z ∈ B := by
              by_contra hznotB
              apply hnKept
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
              · exact Finset.mem_filter.mpr ⟨hvG,
                  Finset.mem_sdiff.mpr ⟨hv1S, hv1B⟩, Finset.mem_sdiff.mpr ⟨hv2S, hv2B⟩⟩
              · exact Finset.mem_product.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hu1S, hu1B⟩, Finset.mem_sdiff.mpr ⟨hu2S, hu2B⟩⟩
              · exact ⟨z, Finset.mem_sdiff.mpr ⟨hzS, hznotB⟩,
                  huv1, huv2, hzu1, hzv1, hzu2, hzv2, hLne, hzL1, hzL2⟩
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(z, v1, v2),
              Finset.mem_product.mpr ⟨hzB, Finset.mem_product.mpr ⟨hv1S, hv2S⟩⟩,
              Finset.mem_image.mpr ⟨(u1, u2), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩)
            · exact Finset.mem_filter.mpr ⟨hu1S, other_on_line hzL1 hzv1⟩
            · exact Finset.mem_filter.mpr ⟨hu2S, other_on_line hzL2 hzv2⟩
  have hF1 : F1.card ≤ 16 * B.card * S.card ^ 2 := endpoint_tuple_bound S B hNC
  have hF2 : F2.card ≤ 16 * B.card * S.card ^ 2 := center_tuple_bound S B hNC
  have h12 : (F1.image m1 ∪ F1.image m2).card ≤ 32 * B.card * S.card ^ 2 := by
    have := (Finset.card_union_le (F1.image m1) (F1.image m2)).trans
      (Nat.add_le_add (Finset.card_image_le.trans hF1) (Finset.card_image_le.trans hF1))
    linarith
  have h123 : (F1.image m1 ∪ F1.image m2 ∪ F1.image m3).card ≤ 48 * B.card * S.card ^ 2 := by
    have := (Finset.card_union_le _ (F1.image m3)).trans
      (Nat.add_le_add h12 (Finset.card_image_le.trans hF1))
    linarith
  have h1234 : (F1.image m1 ∪ F1.image m2 ∪ F1.image m3 ∪ F1.image m4).card ≤
      64 * B.card * S.card ^ 2 := by
    have := (Finset.card_union_le _ (F1.image m4)).trans
      (Nat.add_le_add h123 (Finset.card_image_le.trans hF1))
    linarith
  have hBad : (All \ Kept).card ≤ 80 * B.card * S.card ^ 2 := by
    have hU := (Finset.card_union_le _ F2).trans (Nat.add_le_add h1234 hF2)
    have hle := Finset.card_le_card hcov
    linarith
  have hAll_sub : All ⊆ Kept ∪ (All \ Kept) := fun x hx =>
    if hxK : x ∈ Kept then Finset.mem_union_left _ hxK
    else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)
  rw [hLHS, hRHS]
  exact (Finset.card_le_card hAll_sub).trans
    ((Finset.card_union_le Kept (All \ Kept)).trans (Nat.add_le_add_left hBad Kept.card))
