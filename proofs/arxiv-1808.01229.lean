import OMAStatements.S_arxiv_1808_01229
import Mathlib

open OMA.S_arxiv_1808_01229

lemma x1_ekr {n : ℕ} (S : Finset (Finset (Fin n))) (h : ∀ A ∈ S, ∀ B ∈ S, 1 ≤ (A ∩ B).card) :
    2 * S.card ≤ 2 ^ n := by
  have hdisj : Disjoint S (S.image (fun G => Gᶜ)) := by
    rw [Finset.disjoint_left]
    intro G hG hG'
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG'
    have := h H hH _ hG
    simp at this
  have hcard : (S.image (fun G => Gᶜ)).card = S.card :=
    Finset.card_image_of_injective _ compl_injective
  have hle : (S ∪ S.image (fun G => Gᶜ)).card ≤ 2 ^ n := by
    have := Finset.card_le_univ (S ∪ S.image (fun G => Gᶜ))
    simpa [Fintype.card_finset] using this
  rw [Finset.card_union_of_disjoint hdisj, hcard] at hle
  omega

lemma x1_mem_sigma {n : ℕ} {F : Finset (Finset (Fin n))} {G : Finset (Fin n)}
    (hG : G ∈ sigma F) : ∃ A ∈ F, ∃ s : Finset (Fin n), s.card ≤ 1 ∧ A ⊆ G ∪ s := by
  unfold sigma at hG
  rcases Finset.mem_union.mp hG with h | h
  · exact ⟨G, h, ∅, by simp, by simp⟩
  · obtain ⟨A, hA, a, _, rfl⟩ := Finset.mem_shadow_iff.mp h
    refine ⟨A, hA, {a}, by simp, ?_⟩
    intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [Finset.mem_erase, hxa, hx]

lemma x1_sigma_int {n : ℕ} {F : Finset (Finset (Fin n))} (hF : TwoWiseInt 3 F) :
    ∀ A ∈ sigma F, ∀ B ∈ sigma F, 1 ≤ (A ∩ B).card := by
  intro G1 h1 G2 h2
  obtain ⟨A1, hA1, s1, hs1, hsub1⟩ := x1_mem_sigma h1
  obtain ⟨A2, hA2, s2, hs2, hsub2⟩ := x1_mem_sigma h2
  have h3 := hF A1 hA1 A2 hA2
  have hsub : A1 ∩ A2 ⊆ (G1 ∩ G2) ∪ (s1 ∪ s2) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    have hx1 := hsub1 hx.1
    have hx2 := hsub2 hx.2
    simp only [Finset.mem_union, Finset.mem_inter] at hx1 hx2 ⊢
    tauto
  have := Finset.card_le_card hsub
  have hu := Finset.card_union_le (G1 ∩ G2) (s1 ∪ s2)
  have hu2 := Finset.card_union_le s1 s2
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_01229.main := by
  intro hC2 n F h3 h2
  let U : Finset (Finset (Fin n)) := Finset.univ.filter (fun G => ∃ A ∈ F, A ⊆ G)
  have memU : ∀ G, G ∈ U ↔ ∃ A ∈ F, A ⊆ G := by
    intro G
    simp [U]
  have hFU : F ⊆ U := fun A hA => (memU A).2 ⟨A, hA, Finset.Subset.refl A⟩
  have hUup : IsUpSet U := by
    intro A hA H hAH
    obtain ⟨B, hB, hBA⟩ := (memU A).1 hA
    exact (memU H).2 ⟨B, hB, hBA.trans hAH⟩
  have hU3 : ThreeWiseInt 1 U := by
    intro A hA B hB C hC
    obtain ⟨A', hA', hA'A⟩ := (memU A).1 hA
    obtain ⟨B', hB', hB'B⟩ := (memU B).1 hB
    obtain ⟨C', hC', hC'C⟩ := (memU C).1 hC
    exact (h3 A' hA' B' hB' C' hC').trans (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.inter_subset_inter hA'A hB'B) hC'C))
  have hU2 : TwoWiseInt 3 U := by
    intro A hA B hB
    obtain ⟨A', hA', hA'A⟩ := (memU A).1 hA
    obtain ⟨B', hB', hB'B⟩ := (memU B).1 hB
    exact (h2 A' hA' B' hB').trans (Finset.card_le_card (Finset.inter_subset_inter hA'A hB'B))
  have e1 := hC2 n U hUup hU3
  have e2 := x1_ekr (sigma U) (x1_sigma_int hU2)
  have e3 := Finset.card_le_card hFU
  omega
