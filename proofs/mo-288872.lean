import OMAStatements.S_mo_288872

namespace OMA.Disproof_mo_288872

open OMA.S_mo_288872

private def M : Matrix (Fin 3) (Fin 4) (ZMod 3)
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 1
  | 0, 3 => 1
  | 1, 0 => 2
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => 2
  | 2, 0 => 2
  | 2, 1 => 1
  | 2, 2 => 2
  | 2, 3 => 2

private def S2 : Finset (MinorIndex 3 4) :=
  (Finset.univ : Finset (Fin 3)).powersetCard 2 ×ˢ
    (Finset.univ : Finset (Fin 4)).powersetCard 2

private def A2 : Finset (MinorIndex 3 4) :=
  S2.filter fun P => ¬ ((1 : Fin 3) ∈ P.1 ∧ (2 : Fin 4) ∈ P.2)

private def p0 : MinorIndex 3 4 := ({1}, {2})

private def A : Finset (MinorIndex 3 4) := insert p0 A2

private lemma card2_fin3 (R : Finset (Fin 3)) (hR : R.card = 2) :
    R = {0, 1} ∨ R = {0, 2} ∨ R = {1, 2} := by
  rw [Finset.card_eq_two] at hR
  rcases hR with ⟨a, b, hab, rfl⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · left; rfl
  · right; left; rfl
  · left; exact Finset.pair_comm _ _
  · exact absurd rfl hab
  · right; right; rfl
  · right; left; exact Finset.pair_comm _ _
  · right; right; exact Finset.pair_comm _ _
  · exact absurd rfl hab

private lemma card2_fin4 (C : Finset (Fin 4)) (hC : C.card = 2) :
    C = {0, 1} ∨ C = {0, 2} ∨ C = {0, 3} ∨ C = {1, 2} ∨ C = {1, 3} ∨ C = {2, 3} := by
  rw [Finset.card_eq_two] at hC
  rcases hC with ⟨a, b, hab, rfl⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · left; exact Finset.pair_comm _ _
  · exact absurd rfl hab
  · right; right; right; left; rfl
  · right; right; right; right; left; rfl
  · right; left; exact Finset.pair_comm _ _
  · right; right; right; left; exact Finset.pair_comm _ _
  · exact absurd rfl hab
  · right; right; right; right; right; rfl
  · right; right; left; exact Finset.pair_comm _ _
  · right; right; right; right; left; exact Finset.pair_comm _ _
  · right; right; right; right; right; exact Finset.pair_comm _ _
  · exact absurd rfl hab

private lemma card2_fin3_mem1 (R : Finset (Fin 3)) (hR : R.card = 2) (h1 : (1 : Fin 3) ∈ R) :
    R = {0, 1} ∨ R = {1, 2} := by
  rcases card2_fin3 R hR with rfl | rfl | rfl
  · left; rfl
  · simp at h1
  · right; rfl

private lemma card2_fin4_mem2 (C : Finset (Fin 4)) (hC : C.card = 2) (h2 : (2 : Fin 4) ∈ C) :
    C = {0, 2} ∨ C = {1, 2} ∨ C = {2, 3} := by
  rcases card2_fin4 C hC with rfl | rfl | rfl | rfl | rfl | rfl
  · simp at h2
  · left; rfl
  · simp at h2
  · right; left; rfl
  · simp at h2
  · right; right; rfl

private lemma minorPermanent_2x2 (R : Finset (Fin 3)) (C : Finset (Fin 4))
    (a b : Fin 3) (c d : Fin 4)
    (hR : R.card = 2) (hC : C.card = 2)
    (hr : (List.finRange 3).filter (fun i => i ∈ R) = [a, b])
    (hc : (List.finRange 4).filter (fun j => j ∈ C) = [c, d]) :
    minorPermanent M (R, C) = M a c * M b d + M b c * M a d := by
  unfold minorPermanent
  rw [hR, hC, if_pos rfl]
  dsimp only
  rw [hr, hc]
  simp [List.permutations', List.permutations'Aux, List.zipWith]

private lemma flt3_01 :
    (List.finRange 3).filter (fun i => i ∈ ({0, 1} : Finset (Fin 3))) = [0, 1] := by
  simp [List.finRange]

private lemma flt3_02 :
    (List.finRange 3).filter (fun i => i ∈ ({0, 2} : Finset (Fin 3))) = [0, 2] := by
  simp [List.finRange]

private lemma flt3_12 :
    (List.finRange 3).filter (fun i => i ∈ ({1, 2} : Finset (Fin 3))) = [1, 2] := by
  simp [List.finRange]

private lemma flt4_01 :
    (List.finRange 4).filter (fun j => j ∈ ({0, 1} : Finset (Fin 4))) = [0, 1] := by
  simp [List.finRange]

private lemma flt4_02 :
    (List.finRange 4).filter (fun j => j ∈ ({0, 2} : Finset (Fin 4))) = [0, 2] := by
  simp [List.finRange]

private lemma flt4_03 :
    (List.finRange 4).filter (fun j => j ∈ ({0, 3} : Finset (Fin 4))) = [0, 3] := by
  simp [List.finRange]

private lemma flt4_12 :
    (List.finRange 4).filter (fun j => j ∈ ({1, 2} : Finset (Fin 4))) = [1, 2] := by
  simp [List.finRange]

private lemma flt4_13 :
    (List.finRange 4).filter (fun j => j ∈ ({1, 3} : Finset (Fin 4))) = [1, 3] := by
  simp [List.finRange]

private lemma flt4_23 :
    (List.finRange 4).filter (fun j => j ∈ ({2, 3} : Finset (Fin 4))) = [2, 3] := by
  simp [List.finRange]

private lemma perm_zero_of_bad (P : MinorIndex 3 4)
    (h1 : P.1.card = 2) (h2 : P.2.card = 2)
    (hm1 : (1 : Fin 3) ∈ P.1) (hm2 : (2 : Fin 4) ∈ P.2) :
    minorPermanent M P = 0 := by
  rcases P with ⟨R, C⟩
  dsimp only at h1 h2 hm1 hm2
  rcases card2_fin3_mem1 R h1 hm1 with rfl | rfl <;>
    rcases card2_fin4_mem2 C h2 hm2 with rfl | rfl | rfl
  · rw [minorPermanent_2x2 _ _ 0 1 0 2 h1 h2 flt3_01 flt4_02]; decide
  · rw [minorPermanent_2x2 _ _ 0 1 1 2 h1 h2 flt3_01 flt4_12]; decide
  · rw [minorPermanent_2x2 _ _ 0 1 2 3 h1 h2 flt3_01 flt4_23]; decide
  · rw [minorPermanent_2x2 _ _ 1 2 0 2 h1 h2 flt3_12 flt4_02]; decide
  · rw [minorPermanent_2x2 _ _ 1 2 1 2 h1 h2 flt3_12 flt4_12]; decide
  · rw [minorPermanent_2x2 _ _ 1 2 2 3 h1 h2 flt3_12 flt4_23]; decide

private lemma perm_p0 : minorPermanent M p0 ≠ 0 := by
  have h1 : (List.finRange 3).filter (fun i => i ∈ ({1} : Finset (Fin 3))) = [1] := by
    simp [List.finRange]
  have h2 : (List.finRange 4).filter (fun j => j ∈ ({2} : Finset (Fin 4))) = [2] := by
    simp [List.finRange]
  unfold p0 minorPermanent
  rw [Finset.card_singleton, Finset.card_singleton, if_pos rfl]
  dsimp only
  rw [h1, h2]
  simp [List.permutations', List.permutations'Aux, List.zipWith, M]

private lemma perm_nonzero_A (P : MinorIndex 3 4) (hP : P ∈ A) :
    minorPermanent M P ≠ 0 := by
  rw [A, Finset.mem_insert] at hP
  rcases hP with rfl | hP
  · exact perm_p0
  · simp only [A2, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hP
    rcases P with ⟨R, C⟩
    dsimp only at hP
    rcases hP with ⟨⟨hR, hC⟩, hnot⟩
    rcases card2_fin3 R hR with rfl | rfl | rfl <;>
      rcases card2_fin4 C hC with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [minorPermanent_2x2 _ _ 0 1 0 1 hR hC flt3_01 flt4_01]; decide
    · exact absurd ⟨by simp, by simp⟩ hnot
    · rw [minorPermanent_2x2 _ _ 0 1 0 3 hR hC flt3_01 flt4_03]; decide
    · exact absurd ⟨by simp, by simp⟩ hnot
    · rw [minorPermanent_2x2 _ _ 0 1 1 3 hR hC flt3_01 flt4_13]; decide
    · exact absurd ⟨by simp, by simp⟩ hnot
    · rw [minorPermanent_2x2 _ _ 0 2 0 1 hR hC flt3_02 flt4_01]; decide
    · rw [minorPermanent_2x2 _ _ 0 2 0 2 hR hC flt3_02 flt4_02]; decide
    · rw [minorPermanent_2x2 _ _ 0 2 0 3 hR hC flt3_02 flt4_03]; decide
    · rw [minorPermanent_2x2 _ _ 0 2 1 2 hR hC flt3_02 flt4_12]; decide
    · rw [minorPermanent_2x2 _ _ 0 2 1 3 hR hC flt3_02 flt4_13]; decide
    · rw [minorPermanent_2x2 _ _ 0 2 2 3 hR hC flt3_02 flt4_23]; decide
    · rw [minorPermanent_2x2 _ _ 1 2 0 1 hR hC flt3_12 flt4_01]; decide
    · exact absurd ⟨by simp, by simp⟩ hnot
    · rw [minorPermanent_2x2 _ _ 1 2 0 3 hR hC flt3_12 flt4_03]; decide
    · exact absurd ⟨by simp, by simp⟩ hnot
    · rw [minorPermanent_2x2 _ _ 1 2 1 3 hR hC flt3_12 flt4_13]; decide
    · exact absurd ⟨by simp, by simp⟩ hnot

private lemma antichain_A :
    ∀ P ∈ A, ∀ Q ∈ A, P.1 ⊆ Q.1 → P.2 ⊆ Q.2 → P = Q := by
  intro P hP Q hQ hsub1 hsub2
  rw [A, Finset.mem_insert] at hP hQ
  rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
  · rfl
  · simp only [A2, Finset.mem_filter] at hQ
    have hm1 : (1 : Fin 3) ∈ Q.1 := hsub1 (by simp [p0])
    have hm2 : (2 : Fin 4) ∈ Q.2 := hsub2 (by simp [p0])
    exact absurd ⟨hm1, hm2⟩ hQ.2
  · simp only [A2, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hP
    have hle := Finset.card_le_card hsub1
    have hc : p0.1.card = 1 := by simp [p0]
    omega
  · simp only [A2, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hP hQ
    have e1 : P.1 = Q.1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have e2 : P.2 = Q.2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact Prod.ext e1 e2

private lemma p0_not_mem_A2 : p0 ∉ A2 := by
  intro h
  simp only [A2, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
    Finset.subset_univ, true_and] at h
  have hc : p0.1.card = 1 := by simp [p0]
  omega

private lemma card_A2_ge : 12 ≤ A2.card := by
  have hS2 : S2.card = 18 := by
    simp [S2, Finset.card_product, Finset.card_powersetCard]
    decide
  have hpart :
      (S2.filter fun P => (1 : Fin 3) ∈ P.1 ∧ (2 : Fin 4) ∈ P.2).card + A2.card = S2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext P
      simp only [A2, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro P h1 h2
      simp only [A2, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  have hbad_le :
      (S2.filter fun P => (1 : Fin 3) ∈ P.1 ∧ (2 : Fin 4) ∈ P.2).card ≤ 6 := by
    let Rbad : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
    let Cbad : Finset (Finset (Fin 4)) := {{0, 2}, {1, 2}, {2, 3}}
    have hsub : S2.filter (fun P => (1 : Fin 3) ∈ P.1 ∧ (2 : Fin 4) ∈ P.2) ⊆ Rbad ×ˢ Cbad := by
      intro P hP
      simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hP
      rcases hP with ⟨⟨h1, h2⟩, hm1, hm2⟩
      rw [Finset.mem_product]
      constructor
      · rcases card2_fin3_mem1 P.1 h1 hm1 with h | h <;> simp [Rbad, h]
      · rcases card2_fin4_mem2 P.2 h2 hm2 with h | h | h <;> simp [Cbad, h]
    have hcard : (Rbad ×ˢ Cbad).card ≤ 6 := by
      rw [Finset.card_product]
      have hR : Rbad.card ≤ 2 := by
        calc Rbad.card ≤ ({({1, 2} : Finset (Fin 3))} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
      have hC : Cbad.card ≤ 3 := by
        calc Cbad.card ≤ ({{1, 2}, {2, 3}} : Finset (Finset (Fin 4))).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({({2, 3} : Finset (Fin 4))} : Finset _).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
      exact Nat.mul_le_mul hR hC
    exact le_trans (Finset.card_le_card hsub) hcard
  omega

private lemma card_A_eq : A.card = A2.card + 1 := by
  rw [A, Finset.card_insert_of_notMem p0_not_mem_A2]

private lemma permanentLayer_two_sub : permanentLayer M 2 ⊆ A2 := by
  intro P hP
  simp only [permanentLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hP
  rcases hP with ⟨h1, h2, hnz⟩
  simp only [A2, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  refine ⟨⟨h1, h2⟩, ?_⟩
  rintro ⟨hm1, hm2⟩
  exact hnz (perm_zero_of_bad P h1 h2 hm1 hm2)

private lemma permanentLayer_card_lt (k : ℕ) : (permanentLayer M k).card < A.card := by
  by_cases hk : k = 2
  · subst hk
    have hle := Finset.card_le_card permanentLayer_two_sub
    rw [card_A_eq]
    omega
  · have hsub :
        permanentLayer M k ⊆
          (Finset.univ : Finset (Fin 3)).powersetCard k ×ˢ
            (Finset.univ : Finset (Fin 4)).powersetCard k := by
      intro P hP
      simp only [permanentLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hP.1, hP.2.1⟩
    have hle : (permanentLayer M k).card ≤ Nat.choose 3 k * Nat.choose 4 k := by
      simpa [Finset.card_product, Finset.card_powersetCard] using Finset.card_le_card hsub
    have hchoose : Nat.choose 3 k * Nat.choose 4 k ≤ 12 := by
      match k with
      | 0 => decide
      | 1 => decide
      | 2 => exact absurd rfl hk
      | 3 => decide
      | k + 4 =>
        have h0 : Nat.choose 3 (k + 4) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
    have hA : 13 ≤ A.card := by
      have := card_A2_ge
      rw [card_A_eq]
      omega
    omega

end OMA.Disproof_mo_288872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288872.main) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨k, hk⟩ :=
    h (ZMod 3) 3 4 OMA.Disproof_mo_288872.M OMA.Disproof_mo_288872.A
      OMA.Disproof_mo_288872.perm_nonzero_A
      OMA.Disproof_mo_288872.antichain_A
  exact Nat.not_le_of_lt (OMA.Disproof_mo_288872.permanentLayer_card_lt k) hk
