import OMAStatements.S_mo_112195

namespace OMA.S_mo_112195

open scoped BigOperators

private lemma content_mem_profiles {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    (w : Fin L → α) : content w ∈ profiles α L := by
  simp only [profiles, Finset.mem_filter, Finset.mem_univ, true_and, content]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset α)) (f := w)
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

private lemma card_words_eq_multinomial {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : α → ℕ),
      (∑ b ∈ s, f b) = Fintype.card ι →
      (Finset.univ.filter fun w : ι → α =>
        (∀ i, w i ∈ s) ∧ ∀ b ∈ s, (Finset.univ.filter fun i => w i = b).card = f b).card =
      Nat.multinomial s f := by
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ _ f hsum
    simp only [Finset.sum_empty] at hsum
    have hcard0 : Fintype.card ι = 0 := hsum.symm
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    rw [Nat.multinomial_empty]
    have hfilt : (Finset.univ.filter fun w : ι → α =>
        (∀ i, w i ∈ (∅ : Finset α)) ∧
        ∀ b ∈ (∅ : Finset α), (Finset.univ.filter fun i => w i = b).card = f b) =
        Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        false_implies, implies_true, and_true, iff_true]
      exact fun i => hempty.elim i
    rw [hfilt, Finset.card_univ, Fintype.card_fun, hcard0, pow_zero]
  | @insert a s ha ih =>
    intro ι _ _ f hsum
    rw [Finset.sum_insert ha] at hsum
    rw [Nat.multinomial_insert ha f]
    let P : (ι → α) → Prop := fun w =>
      (∀ i, w i ∈ insert a s) ∧
      ∀ b ∈ insert a s, (Finset.univ.filter fun i => w i = b).card = f b
    let F : Finset ι → Finset (ι → α) := fun u =>
      Finset.univ.filter fun w => P w ∧ (Finset.univ.filter fun i => w i = a) = u
    have hbiUnion : (Finset.univ.filter P) =
        ((Finset.univ : Finset ι).powersetCard (f a)).biUnion F := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ, F]
      constructor
      · intro hw
        refine ⟨Finset.univ.filter fun i => w i = a, ?_, hw, rfl⟩
        exact hw.2 a (Finset.mem_insert_self a s)
      · rintro ⟨u, _, hw, _⟩
        exact hw
    have hdisj : Set.PairwiseDisjoint
        (((Finset.univ : Finset ι).powersetCard (f a)) : Set (Finset ι)) F := by
      intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hw₁ hw₂
      exact hne (hw₁.2.symm.trans hw₂.2)
    rw [hbiUnion, Finset.card_biUnion hdisj]
    have hFcard : ∀ u ∈ (Finset.univ : Finset ι).powersetCard (f a),
        (F u).card = Nat.multinomial s f := by
      intro u hu
      rw [Finset.mem_powersetCard] at hu
      have hucard : u.card = f a := hu.2
      have hcompl_card : Fintype.card ↥(uᶜ : Finset ι) = ∑ b ∈ s, f b := by
        rw [Fintype.card_coe, Finset.card_compl, hucard, ← hsum]
        omega
      rw [← ih (ι := ↥(uᶜ : Finset ι)) f hcompl_card.symm]
      refine Finset.card_bij
        (fun w _ (i : ↥(uᶜ : Finset ι)) => w i.1) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, P] at hw ⊢
        rcases hw with ⟨⟨hmem, hcnt⟩, hfib⟩
        refine ⟨?_, ?_⟩
        · intro i
          have hnotu : i.1 ∉ u := Finset.mem_compl.mp i.2
          have hne : w i.1 ≠ a := by
            intro hwa
            have hi_mem : i.1 ∈ Finset.univ.filter (fun j => w j = a) := by
              simp [hwa]
            rw [hfib] at hi_mem
            exact hnotu hi_mem
          exact (Finset.mem_insert.mp (hmem i.1)).resolve_left hne
        · intro b hb
          have hba : b ≠ a := fun h => ha (h ▸ hb)
          rw [← hcnt b (Finset.mem_insert_of_mem hb)]
          refine Finset.card_bij (fun (i : ↥(uᶜ : Finset ι)) _ => i.1) ?_ ?_ ?_
          · intro i hi
            simpa using hi
          · intro i₁ _ i₂ _ h
            exact Subtype.ext h
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hnotu : i ∉ u := by
              rw [← hfib]
              simp [hi, hba]
            exact ⟨⟨i, Finset.mem_compl.mpr hnotu⟩, by simpa using hi, rfl⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, P] at hw₁ hw₂
        funext i
        by_cases hi : i ∈ u
        · have h1 : w₁ i = a := by
            have := hi
            rw [← hw₁.2] at this
            simpa using this
          have h2 : w₂ i = a := by
            have := hi
            rw [← hw₂.2] at this
            simpa using this
          exact h1.trans h2.symm
        · exact congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩
      · intro w' hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
        rcases hw' with ⟨hmem', hcnt'⟩
        let w : ι → α := fun i =>
          if h : i ∈ u then a else w' ⟨i, Finset.mem_compl.mpr h⟩
        have hfib : (Finset.univ.filter fun i => w i = a) = u := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
          by_cases hi : i ∈ u
          · simp [hi]
          · simp only [hi, iff_false]
            intro hwa
            exact ha (hwa ▸ hmem' ⟨i, Finset.mem_compl.mpr hi⟩)
        refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, P]
          refine ⟨⟨?_, ?_⟩, hfib⟩
          · intro i
            simp only [w]
            split_ifs with hi
            · exact Finset.mem_insert_self a s
            · exact Finset.mem_insert_of_mem (hmem' _)
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · rw [hfib, hucard]
            · have hba : b ≠ a := fun h => ha (h ▸ hbs)
              rw [← hcnt' b hbs]
              symm
              refine Finset.card_bij (fun (i : ↥(uᶜ : Finset ι)) _ => i.1) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                have hnotu : i.1 ∉ u := Finset.mem_compl.mp i.2
                simpa [w, dif_neg hnotu] using hi
              · intro i₁ _ i₂ _ h
                exact Subtype.ext h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hnotu : i ∉ u := by
                  intro hiu
                  simp only [w, dif_pos hiu] at hi
                  exact hba hi.symm
                refine ⟨⟨i, Finset.mem_compl.mpr hnotu⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                simpa [w, dif_neg hnotu] using hi
        · funext i
          have hnotu : i.1 ∉ u := Finset.mem_compl.mp i.2
          simp [w, dif_neg hnotu]
    rw [Finset.sum_congr rfl hFcard, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, ← hsum, smul_eq_mul]

private lemma card_content_eq_multinomial {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    (p : α → Fin (L + 1)) (hp : p ∈ profiles α L) :
    (Finset.univ.filter fun w : Fin L → α => content w = p).card =
      Nat.multinomial Finset.univ (fun a => (p a : ℕ)) := by
  simp only [profiles, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h := card_words_eq_multinomial (Finset.univ : Finset α) (ι := Fin L)
    (fun a => (p a : ℕ)) (by simpa using hp)
  rw [← h]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_implies, implies_true]
  constructor
  · intro hwp a
    rw [← hwp]
    rfl
  · intro hcnt
    funext a
    exact Fin.ext (hcnt a)

end OMA.S_mo_112195

theorem OMA.solution : type_of% @OMA.S_mo_112195.main := by
  open OMA.S_mo_112195 in
  intro α _ _ L k inventory
  constructor
  · rintro ⟨W, hWcard, hWinv⟩
    let x : (α → Fin (L + 1)) → ℕ := fun p => (W.filter fun w => content w = p).card
    refine ⟨x, ?_, ?_, ?_⟩
    · intro p hp
      rw [← card_content_eq_multinomial p hp]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ W))
    · have hsum := Finset.card_eq_sum_card_fiberwise
        (s := W) (t := profiles α L) (f := content)
        (fun w _ => content_mem_profiles w)
      rw [← hsum, hWcard]
    · intro a
      have hfib : ∑ p ∈ profiles α L, x p * (p a : ℕ) =
          ∑ w ∈ W, (content w a : ℕ) := by
        calc
          ∑ p ∈ profiles α L, x p * (p a : ℕ)
              = ∑ p ∈ profiles α L, ∑ w ∈ W.filter (fun w => content w = p), (content w a : ℕ) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                have hconst : ∀ w ∈ W.filter (fun w => content w = p),
                    (content w a : ℕ) = (p a : ℕ) := by
                  intro w hw
                  rw [(Finset.mem_filter.mp hw).2]
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          _ = ∑ w ∈ W, (content w a : ℕ) :=
                Finset.sum_fiberwise_of_maps_to (fun w _ => content_mem_profiles w) _
      rw [hfib]
      exact hWinv a
  · rintro ⟨x, hxle, hxsum, hxinv⟩
    have hex : ∀ p, ∃ S : Finset (Fin L → α),
        (p ∈ profiles α L → S ⊆ Finset.univ.filter (fun w => content w = p) ∧ S.card = x p) := by
      intro p
      by_cases hp : p ∈ profiles α L
      · have hle : x p ≤ (Finset.univ.filter fun w : Fin L → α => content w = p).card := by
          rw [card_content_eq_multinomial p hp]
          exact hxle p hp
        rcases Finset.exists_subset_card_eq hle with ⟨S, hSsub, hScard⟩
        exact ⟨S, fun _ => ⟨hSsub, hScard⟩⟩
      · exact ⟨∅, fun h => False.elim (hp h)⟩
    choose S hS using hex
    let W : Finset (Fin L → α) := (profiles α L).biUnion S
    have hdisj : Set.PairwiseDisjoint (profiles α L : Set (α → Fin (L + 1))) S := by
      intro p hp q hq hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro w hwp hwq
      have h1 := (Finset.mem_filter.mp ((hS p hp).1 hwp)).2
      have h2 := (Finset.mem_filter.mp ((hS q hq).1 hwq)).2
      exact hne (h1.symm.trans h2)
    refine ⟨W, ?_, ?_⟩
    · rw [Finset.card_biUnion hdisj]
      calc
        ∑ p ∈ profiles α L, (S p).card = ∑ p ∈ profiles α L, x p :=
          Finset.sum_congr rfl fun p hp => (hS p hp).2
        _ = k := hxsum
    · intro a
      rw [Finset.sum_biUnion hdisj]
      have heq : ∑ p ∈ profiles α L, ∑ w ∈ S p, (content w a : ℕ) =
          ∑ p ∈ profiles α L, x p * (p a : ℕ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hconst : ∀ w ∈ S p, (content w a : ℕ) = (p a : ℕ) := by
          intro w hw
          rw [(Finset.mem_filter.mp ((hS p hp).1 hw)).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, (hS p hp).2]
      rw [heq]
      exact hxinv a
