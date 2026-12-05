import FormalConjectures.ErdosProblems.«21»

/-!
Problem: Erdős Problem 21 — lower bound `(8 / 3) * n - 3 ≤ Erdos21.f n`.
Proved by pure-`ℕ` strong induction on subfamilies `H ⊆ F` of an `(n + 1)`-uniform intersecting
family using pigeonhole degree selection (`d ∈ {2, 3, 4}`).
-/

open Finset

theorem OMA.solution : type_of% @Erdos21.erdos_21.variants.lower := by
  intro n
  rcases n with _ | n
  · linarith [Nat.cast_nonneg (α := ℝ) (Erdos21.f 0)]
  · have hne : {m | ∃ F, Erdos21.IsErdosLovaszFamily (n + 1) F ∧ F.card = m}.Nonempty := by
      let U := range (2 * n + 1)
      have hU : U.card = 2 * n + 1 := card_range _
      refine ⟨_, U.powersetCard (n + 1), ⟨fun _ h => (mem_powersetCard.mp h).2, ?_, ?_⟩, rfl⟩
      · intro A hA B hB
        simp only [mem_powersetCard] at hA hB
        have := card_le_card (union_subset hA.1 hB.1)
        have := card_union_add_card_inter A B
        exact card_pos.mp (by omega)
      · intro S hS
        have := card_le_card_sdiff_add_card (s := U) (t := S)
        obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (by omega : n + 1 ≤ (U \ S).card)
        exact ⟨A, mem_powersetCard.mpr ⟨hA.trans sdiff_subset, hAc⟩,
          disjoint_sdiff_self_right.mono_right hA⟩
    obtain ⟨F, hF, hFcard⟩ := Nat.sInf_mem hne
    have htr : ∀ H ⊆ F, ∃ S, (∀ A ∈ H, (S ∩ A).Nonempty) ∧
        2 * S.card ≤ H.card + 1 ∧ 6 * S.card ≤ 2 * H.card + n + 5 ∧
        12 * S.card ≤ 3 * H.card + 4 * n + 13 := by
      intro H
      induction hm : H.card using Nat.strong_induction_on generalizing H with
      | h m ih =>
        intro hHF
        rcases m with _ | _ | m
        · exact ⟨∅, by simp [card_eq_zero.mp hm]⟩
        · obtain ⟨A₀, rfl⟩ := card_eq_one.mp hm
          obtain ⟨v, hv⟩ := card_pos.mp (by rw [hF.1 A₀ (hHF (by simp))]; omega)
          exact ⟨{v}, fun _ h => ⟨v, by simp [mem_singleton.mp h, hv]⟩, by simp; omega⟩
        · let d := if 2 * n + 4 ≤ m + 2 then 4 else if n + 3 ≤ m + 2 then 3 else 2
          have hdeg : ∃ v, d ≤ (H.filter (v ∈ ·)).card := by
            obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < H.card)
            by_contra h
            push Not at h
            have hle : H.card - 1 ≤ A₀.card * (d - 2) := by
              rw [← card_erase_of_mem hA₀]
              refine ((card_le_card fun A hA => ?_).trans
                (card_biUnion_le (t := fun v => (H.filter (v ∈ ·)).erase A₀))).trans
                (sum_le_card_nsmul A₀ _ (d - 2) fun v hv => ?_)
              · obtain ⟨v, hv⟩ := hF.2.1 A₀ (hHF hA₀) A (hHF (mem_of_mem_erase hA))
                simp only [mem_erase, mem_inter, mem_biUnion, mem_filter] at hA hv ⊢
                exact ⟨v, hv.1, hA.1, hA.2, hv.2⟩
              · rw [card_erase_of_mem (mem_filter.mpr ⟨hA₀, hv⟩)]
                have := h v
                omega
            have := hF.1 A₀ (hHF hA₀)
            dsimp [d] at hle
            split_ifs at hle <;> omega
          obtain ⟨v, hv⟩ := hdeg
          dsimp [d] at hv
          let H' := H.filter (v ∉ ·)
          have hsplit : (H.filter (v ∈ ·)).card + H'.card = m + 2 :=
            hm ▸ card_filter_add_card_filter_not (v ∈ ·)
          obtain ⟨S', hS', h1, h2, h3⟩ :=
            ih H'.card (by split_ifs at hv <;> omega) H' rfl ((filter_subset _ H).trans hHF)
          refine ⟨insert v S', fun A hA =>
            if hvA : v ∈ A then ⟨v, by simp [hvA]⟩
            else (hS' A (mem_filter.mpr ⟨hA, hvA⟩)).mono
              (inter_subset_inter_right (subset_insert v S')), ?_⟩
          have := card_insert_le v S'
          split_ifs at hv <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨S, hS, _, _, h3⟩ := htr F Subset.rfl
    have : n + 1 ≤ S.card := by
      by_contra hlt
      obtain ⟨A, hA, hdisj⟩ := hF.2.2 S (by omega)
      exact not_disjoint_iff_nonempty_inter.mpr (hS A hA) hdisj
    have hbound : 8 * (n + 1) ≤ 3 * F.card + 9 := by omega
    rify at hbound
    unfold Erdos21.f
    rw [← hFcard]
    push_cast
    linarith
