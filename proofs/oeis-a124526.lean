import OMAStatements.S_oeis_a124526
import Mathlib

open OMA.S_oeis_a124526
open Finset

namespace OMA.S_oeis_a124526.Proof

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_finpartition_eq_stirlingSecond :
    ∀ (m : ℕ) (s : Finset ℕ), s.card = m → ∀ i : ℕ,
      ((Finset.univ : Finset (Finpartition s)).filter (fun P => P.parts.card = i)).card =
      Nat.stirlingSecond m i := by
  intro m
  induction m with
  | zero =>
    intro s hs i
    have hs0 : s = (⊥ : Finset ℕ) := Finset.card_eq_zero.mp hs
    subst hs0
    cases i with
    | zero =>
      have hfilt : (Finset.univ.filter (fun P : Finpartition (⊥ : Finset ℕ) => P.parts.card = 0)) =
          Finset.univ := by
        ext P
        simp only [mem_filter, mem_univ, true_and, iff_true]
        have hP : P = Finpartition.empty (Finset ℕ) := Subsingleton.elim _ _
        subst hP
        rfl
      rw [hfilt, card_univ]
      exact Fintype.card_unique
    | succ k =>
      have hfilt : (Finset.univ.filter (fun P : Finpartition (⊥ : Finset ℕ) => P.parts.card = k + 1)) =
          ∅ := by
        ext P
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have hP : P = Finpartition.empty (Finset ℕ) := Subsingleton.elim _ _
        subst hP
        simp [Finpartition.empty]
      rw [hfilt, card_empty]
      rfl
  | succ m ih =>
    intro s hs i
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    set t := s.erase a
    have hat : a ∉ t := Finset.notMem_erase a s
    have ht_card : t.card = m := by
      have h1 : t.card = s.card - 1 := Finset.card_erase_of_mem ha
      omega
    have hinsert : insert a t = s := Finset.insert_erase ha
    cases i with
    | zero =>
      have hfilt : (Finset.univ.filter (fun P : Finpartition s => P.parts.card = 0)) = ∅ := by
        ext P
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have hne_s : s ≠ ⊥ := by
          intro h
          rw [bot_eq_empty] at h
          rw [h] at ha
          exact Finset.notMem_empty a ha
        have hne_parts := P.parts_nonempty hne_s
        exact Finset.card_ne_zero.mpr hne_parts
      rw [hfilt, card_empty]
      rfl
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      set S := (Finset.univ : Finset (Finpartition s)).filter (fun P => P.parts.card = k + 1)
      set S1 := S.filter (fun P => {a} ∈ P.parts)
      set S2 := S.filter (fun P => {a} ∉ P.parts)
      have hsplit : S.card = S1.card + S2.card :=
        (card_filter_add_not S (fun P => {a} ∈ P.parts)).symm
      rw [hsplit]
      have hS1 : S1.card = Nat.stirlingSecond m k := by
        rw [← ih t ht_card k]
        refine Finset.card_nbij'
          (fun P =>
            if h : {a} ∈ P.parts then
              { parts := P.parts.erase {a}
                supIndep := P.supIndep.subset (Finset.erase_subset _ _)
                sup_parts := by
                  ext x
                  simp only [Finset.mem_sup, id_eq, Finset.mem_erase]
                  constructor
                  · rintro ⟨B, ⟨hBne, hBP⟩, hxB⟩
                    have hxs : x ∈ s := P.le hBP hxB
                    have hxa : x ≠ a := by
                      intro hxa
                      subst hxa
                      have hdisj := P.supIndep.pairwiseDisjoint hBP h hBne
                      exact Finset.disjoint_left.mp hdisj hxB (Finset.mem_singleton_self x)
                    exact Finset.mem_erase.mpr ⟨hxa, hxs⟩
                  · intro hxt
                    have hxa : x ≠ a := (Finset.mem_erase.mp hxt).1
                    have hxs : x ∈ s := (Finset.mem_erase.mp hxt).2
                    obtain ⟨B, hBP, hxB⟩ := P.exists_mem hxs
                    have hBne : B ≠ {a} := by
                      intro hBeq
                      rw [hBeq, Finset.mem_singleton] at hxB
                      exact hxa hxB
                    exact ⟨B, ⟨hBne, hBP⟩, hxB⟩
                bot_notMem := fun hbot => P.bot_notMem (Finset.mem_of_mem_erase hbot) }
            else ⊥)
          (fun Q =>
            { parts := insert {a} Q.parts
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]
                intro B₁ hB₁ B₂ hB₂ hne12
                dsimp only [Function.onFun, id_eq]
                simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hB₁ hB₂
                rcases hB₁ with rfl | hB₁ <;> rcases hB₂ with rfl | hB₂
                · exact absurd rfl hne12
                · rw [Finset.disjoint_singleton_left]
                  intro haB₂
                  exact hat (Q.le hB₂ haB₂)
                · rw [Finset.disjoint_singleton_right]
                  intro haB₁
                  exact hat (Q.le hB₁ haB₁)
                · exact Q.supIndep.pairwiseDisjoint hB₁ hB₂ hne12
              sup_parts := by
                rw [Finset.sup_insert, id_eq, Q.sup_parts]
                ext x
                simp only [Finset.sup_eq_union, Finset.mem_union, Finset.mem_singleton]
                rw [← hinsert, Finset.mem_insert]
              bot_notMem := by
                intro hbot
                rcases Finset.mem_insert.mp hbot with heq | hmem
                · exact Finset.singleton_ne_empty a heq.symm
                · exact Q.bot_notMem hmem })
          ?_ ?_ ?_ ?_
        · intro P hP
          simp only [Finset.mem_coe, S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
          rw [dif_pos hP.2]
          dsimp only
          rw [Finset.card_erase_of_mem hP.2, hP.1]
          omega
        · intro Q hQ
          simp only [Finset.mem_coe, S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
          have hnot : {a} ∉ Q.parts := by
            intro hmem
            exact hat (Q.le hmem (Finset.mem_singleton_self a))
          exact ⟨by rw [Finset.card_insert_of_notMem hnot, hQ], Finset.mem_insert_self _ _⟩
        · intro P hP
          simp only [Finset.mem_coe, S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          dsimp only
          rw [dif_pos hP.2]
          ext
          simp only [Finset.insert_erase hP.2]
        · intro Q hQ
          dsimp only
          have hnot : {a} ∉ Q.parts := by
            intro hmem
            exact hat (Q.le hmem (Finset.mem_singleton_self a))
          rw [dif_pos (Finset.mem_insert_self {a} Q.parts)]
          ext
          simp only [Finset.erase_insert hnot]
      have hS2 : S2.card = (k + 1) * Nat.stirlingSecond m (k + 1) := by
        set T := (Finset.univ : Finset (Finpartition t)).filter (fun Q => Q.parts.card = k + 1)
        have hTcard : T.card = Nat.stirlingSecond m (k + 1) := ih t ht_card (k + 1)
        have hsigma :
            (T.sigma fun Q => Q.parts).card = (k + 1) * T.card := by
          rw [Finset.card_sigma]
          have hconst : ∑ Q ∈ T, Q.parts.card = ∑ _Q ∈ T, (k + 1) :=
            Finset.sum_congr rfl fun Q hQ => (Finset.mem_filter.mp hQ).2
          rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hTcard, ← hsigma]
        refine Finset.card_nbij'
          (fun P =>
            if h : {a} ∉ P.parts then
              let B := P.part a
              let Q : Finpartition t :=
                { parts := insert (B.erase a) (P.parts.erase B)
                  supIndep := by
                    rw [Finset.supIndep_iff_pairwiseDisjoint]
                    intro X hX Y hY hneXY
                    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
                      Finset.mem_erase] at hX hY
                    have hBP : B ∈ P.parts := P.part_mem.mpr ha
                    rcases hX with rfl | ⟨hXne, hXP⟩ <;> rcases hY with rfl | ⟨hYne, hYP⟩
                    · exact absurd rfl hneXY
                    · exact (P.supIndep.pairwiseDisjoint hBP hYP hYne.symm).mono_left
                        (Finset.erase_subset _ _)
                    · exact (P.supIndep.pairwiseDisjoint hXP hBP hXne).mono_right
                        (Finset.erase_subset _ _)
                    · exact P.supIndep.pairwiseDisjoint hXP hYP hneXY
                  sup_parts := by
                    have hBP : B ∈ P.parts := P.part_mem.mpr ha
                    ext x
                    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
                    constructor
                    · rintro ⟨X, rfl | ⟨hXne, hXP⟩, hxX⟩
                      · have hxa : x ≠ a := (Finset.mem_erase.mp hxX).1
                        have hxB : x ∈ B := (Finset.mem_erase.mp hxX).2
                        exact Finset.mem_erase.mpr ⟨hxa, P.le hBP hxB⟩
                      · have hxs : x ∈ s := P.le hXP hxX
                        have hxa : x ≠ a := by
                          intro hxa; subst hxa
                          have hdisj := P.supIndep.pairwiseDisjoint hXP hBP hXne
                          exact Finset.disjoint_left.mp hdisj hxX (P.mem_part ha)
                        exact Finset.mem_erase.mpr ⟨hxa, hxs⟩
                    · intro hxt
                      have hxa : x ≠ a := (Finset.mem_erase.mp hxt).1
                      have hxs : x ∈ s := (Finset.mem_erase.mp hxt).2
                      obtain ⟨X, hXP, hxX⟩ := P.exists_mem hxs
                      by_cases hXB : X = B
                      · subst hXB
                        exact ⟨B.erase a, Or.inl rfl, Finset.mem_erase.mpr ⟨hxa, hxX⟩⟩
                      · exact ⟨X, Or.inr ⟨hXB, hXP⟩, hxX⟩
                  bot_notMem := by
                    simp only [Finset.mem_insert, Finset.mem_erase, bot_eq_empty]
                    rintro (hemp | ⟨_, hbot⟩)
                    · have hBP : B ∈ P.parts := P.part_mem.mpr ha
                      have haB : a ∈ B := P.mem_part ha
                      have hBeq : B = {a} := by
                        ext x
                        simp only [Finset.mem_singleton]
                        constructor
                        · intro hx
                          by_contra hxa
                          have hmem : x ∈ B.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
                          rw [← hemp] at hmem
                          exact Finset.notMem_empty x hmem
                        · rintro rfl; exact haB
                      exact h (hBeq ▸ hBP)
                    · exact P.bot_notMem hbot }
              ⟨Q, B.erase a⟩
            else ⟨⊥, ∅⟩)
          (fun x =>
            if h : x.2 ∈ x.1.parts then
              { parts := insert (insert a x.2) (x.1.parts.erase x.2)
                supIndep := by
                  rw [Finset.supIndep_iff_pairwiseDisjoint]
                  intro X hX Y hY hneXY
                  dsimp only [Function.onFun, id_eq]
                  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
                    Finset.mem_erase] at hX hY
                  rcases hX with rfl | ⟨hXne, hXQ⟩ <;> rcases hY with rfl | ⟨hYne, hYQ⟩
                  · exact absurd rfl hneXY
                  · rw [Finset.disjoint_insert_left]
                    exact ⟨fun haY => hat (x.1.le hYQ haY),
                      x.1.supIndep.pairwiseDisjoint h hYQ hYne.symm⟩
                  · rw [Finset.disjoint_insert_right]
                    exact ⟨fun haX => hat (x.1.le hXQ haX),
                      x.1.supIndep.pairwiseDisjoint hXQ h hXne⟩
                  · exact x.1.supIndep.pairwiseDisjoint hXQ hYQ hneXY
                sup_parts := by
                  ext y
                  simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨X, rfl | ⟨_, hXQ⟩, hyX⟩
                    · rcases Finset.mem_insert.mp hyX with rfl | hy2
                      · exact ha
                      · exact Finset.mem_of_mem_erase (x.1.le h hy2)
                    · exact Finset.mem_of_mem_erase (x.1.le hXQ hyX)
                  · intro hys
                    by_cases hya : y = a
                    · subst hya
                      exact ⟨insert y x.2, Or.inl rfl, Finset.mem_insert_self _ _⟩
                    · have hyt : y ∈ t := Finset.mem_erase.mpr ⟨hya, hys⟩
                      obtain ⟨X, hXQ, hyX⟩ := x.1.exists_mem hyt
                      by_cases hX2 : X = x.2
                      · subst hX2
                        exact ⟨insert a x.2, Or.inl rfl, Finset.mem_insert_of_mem hyX⟩
                      · exact ⟨X, Or.inr ⟨hX2, hXQ⟩, hyX⟩
                bot_notMem := by
                  simp only [Finset.mem_insert, Finset.mem_erase, bot_eq_empty]
                  rintro (hemp | ⟨_, hbot⟩)
                  · exact Finset.insert_ne_empty a x.2 hemp.symm
                  · exact x.1.bot_notMem hbot }
            else ⊥)
          ?_ ?_ ?_ ?_
        · intro P hP
          simp only [Finset.mem_coe, S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          dsimp only
          rw [dif_pos hP.2]
          simp only [Finset.mem_coe, Finset.mem_sigma, T, Finset.mem_filter, Finset.mem_univ,
            true_and]
          have hBP : P.part a ∈ P.parts := P.part_mem.mpr ha
          have hnotmem : (P.part a).erase a ∉ P.parts.erase (P.part a) := by
            intro hmem
            have hne := (Finset.mem_erase.mp hmem).1
            have hmemP := (Finset.mem_erase.mp hmem).2
            have hne_er : ((P.part a).erase a).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hBeq : P.part a = {a} := by
                ext x; simp only [Finset.mem_singleton]
                constructor
                · intro hx; by_contra hxa
                  have hm := Finset.mem_erase.mpr ⟨hxa, hx⟩
                  rw [hemp] at hm; exact Finset.notMem_empty x hm
                · rintro rfl; exact P.mem_part ha
              exact hP.2 (hBeq ▸ hBP)
            obtain ⟨y, hy⟩ := hne_er
            have hdisj := P.supIndep.pairwiseDisjoint hmemP hBP hne
            exact Finset.disjoint_left.mp hdisj hy (Finset.mem_of_mem_erase hy)
          refine ⟨?_, Finset.mem_insert_self _ _⟩
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hBP, hP.1]
          omega
        · rintro ⟨Q, B⟩ hx
          simp only [Finset.mem_coe, Finset.mem_sigma, T, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          dsimp only
          rw [dif_pos hx.2]
          simp only [Finset.mem_coe, S2, S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnotmem : insert a B ∉ Q.parts.erase B := by
            intro hmem
            have hmemQ := (Finset.mem_erase.mp hmem).2
            exact hat (Q.le hmemQ (Finset.mem_insert_self a B))
          have hcard_eq : (insert (insert a B) (Q.parts.erase B)).card = k + 1 := by
            rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hx.2, hx.1]
            omega
          refine ⟨hcard_eq, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_erase]
          rintro (heq | ⟨_, hmemQ⟩)
          · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hx.2)
            obtain ⟨y, hy⟩ := hBne
            have hy_mem : y ∈ ({a} : Finset ℕ) := by
              rw [heq]; exact Finset.mem_insert_of_mem hy
            rw [Finset.mem_singleton] at hy_mem
            subst hy_mem
            exact hat (Q.le hx.2 hy)
          · exact hat (Q.le hmemQ (Finset.mem_singleton_self a))
        · intro P hP
          simp only [Finset.mem_coe, S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          dsimp only
          rw [dif_pos hP.2]
          dsimp only
          have hmem_ins : (P.part a).erase a ∈ insert ((P.part a).erase a) (P.parts.erase (P.part a)) :=
            Finset.mem_insert_self _ _
          rw [dif_pos hmem_ins]
          have hBP : P.part a ∈ P.parts := P.part_mem.mpr ha
          have haB : a ∈ P.part a := P.mem_part ha
          have hnotmem : (P.part a).erase a ∉ P.parts.erase (P.part a) := by
            intro hmem
            have hne := (Finset.mem_erase.mp hmem).1
            have hmemP := (Finset.mem_erase.mp hmem).2
            have hne_er : ((P.part a).erase a).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hBeq : P.part a = {a} := by
                ext x; simp only [Finset.mem_singleton]
                constructor
                · intro hx; by_contra hxa
                  have hm := Finset.mem_erase.mpr ⟨hxa, hx⟩
                  rw [hemp] at hm; exact Finset.notMem_empty x hm
                · rintro rfl; exact haB
              exact hP.2 (hBeq ▸ hBP)
            obtain ⟨y, hy⟩ := hne_er
            have hdisj := P.supIndep.pairwiseDisjoint hmemP hBP hne
            exact Finset.disjoint_left.mp hdisj hy (Finset.mem_of_mem_erase hy)
          ext
          dsimp only
          rw [Finset.erase_insert hnotmem, Finset.insert_erase haB, Finset.insert_erase hBP]
        · rintro ⟨Q, B⟩ hx
          simp only [Finset.mem_coe, Finset.mem_sigma, T, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          dsimp only
          rw [dif_pos hx.2]
          set P' : Finpartition s :=
            { parts := insert (insert a B) (Q.parts.erase B)
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]
                intro X hX Y hY hneXY
                dsimp only [Function.onFun, id_eq]
                simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
                  Finset.mem_erase] at hX hY
                rcases hX with rfl | ⟨hXne, hXQ⟩ <;> rcases hY with rfl | ⟨hYne, hYQ⟩
                · exact absurd rfl hneXY
                · rw [Finset.disjoint_insert_left]
                  exact ⟨fun haY => hat (Q.le hYQ haY),
                    Q.supIndep.pairwiseDisjoint hx.2 hYQ hYne.symm⟩
                · rw [Finset.disjoint_insert_right]
                  exact ⟨fun haX => hat (Q.le hXQ haX),
                    Q.supIndep.pairwiseDisjoint hXQ hx.2 hXne⟩
                · exact Q.supIndep.pairwiseDisjoint hXQ hYQ hneXY
              sup_parts := by
                ext y
                simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨X, rfl | ⟨_, hXQ⟩, hyX⟩
                  · rcases Finset.mem_insert.mp hyX with rfl | hy2
                    · exact ha
                    · exact Finset.mem_of_mem_erase (Q.le hx.2 hy2)
                  · exact Finset.mem_of_mem_erase (Q.le hXQ hyX)
                · intro hys
                  by_cases hya : y = a
                  · subst hya
                    exact ⟨insert y B, Or.inl rfl, Finset.mem_insert_self _ _⟩
                  · have hyt : y ∈ t := Finset.mem_erase.mpr ⟨hya, hys⟩
                    obtain ⟨X, hXQ, hyX⟩ := Q.exists_mem hyt
                    by_cases hX2 : X = B
                    · exact ⟨insert a B, Or.inl rfl, Finset.mem_insert_of_mem (hX2 ▸ hyX)⟩
                    · exact ⟨X, Or.inr ⟨hX2, hXQ⟩, hyX⟩
              bot_notMem := by
                simp only [Finset.mem_insert, Finset.mem_erase, bot_eq_empty]
                rintro (hemp | ⟨_, hbot⟩)
                · exact Finset.insert_ne_empty a B hemp.symm
                · exact Q.bot_notMem hbot }
          have hnot_sing : {a} ∉ P'.parts := by
            simp only [P', Finset.mem_insert, Finset.mem_erase]
            rintro (heq | ⟨_, hmemQ⟩)
            · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hx.2)
              obtain ⟨y, hy⟩ := hBne
              have hy_mem : y ∈ ({a} : Finset ℕ) := by
                rw [heq]; exact Finset.mem_insert_of_mem hy
              rw [Finset.mem_singleton] at hy_mem
              subst hy_mem
              exact hat (Q.le hx.2 hy)
            · exact hat (Q.le hmemQ (Finset.mem_singleton_self a))
          have hpart_a : P'.part a = insert a B := by
            exact P'.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
          have ha_not_B : a ∉ B := fun h => hat (Q.le hx.2 h)
          have herase_a : (insert a B).erase a = B := Finset.erase_insert ha_not_B
          have hnotmem : insert a B ∉ Q.parts.erase B := by
            intro hmem
            exact hat (Q.le (Finset.mem_erase.mp hmem).2 (Finset.mem_insert_self a B))
          rw [dif_pos hnot_sing]
          refine Sigma.ext ?_ ?_
          · apply Finpartition.ext
            dsimp only
            rw [hpart_a, herase_a]
            simp only [P', Finset.erase_insert hnotmem, Finset.insert_erase hx.2]
          · rw [heq_eq_eq]
            dsimp only
            rw [hpart_a, herase_a]
      omega

private lemma card_marked_partitions (s : Finset ℕ) (k : ℕ) :
    (∑ P : Finpartition s, (P.parts.powersetCard k).card) = a049020 s.card k := by
  have h1 : ∀ P : Finpartition s, (P.parts.powersetCard k).card = P.parts.card.choose k :=
    fun P => Finset.card_powersetCard k P.parts
  simp_rw [h1]
  have hle : ∀ P : Finpartition s, P.parts.card ∈ Finset.range (s.card + 1) := fun P =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : Finpartition s => P.parts.card)
    (fun P _ => hle P)]
  unfold a049020
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∑ P ∈ Finset.univ.filter (fun P : Finpartition s => P.parts.card = i),
      P.parts.card.choose k =
      ∑ _P ∈ Finset.univ.filter (fun P : Finpartition s => P.parts.card = i), i.choose k :=
    Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, card_finpartition_eq_stirlingSecond s.card s rfl i]

private lemma card_even_Icc (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun x => x % 2 = 0)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [hsplit, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1), ih]; omega
    · rw [ih]; omega

private lemma card_odd_Icc (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun x => x % 2 = 1)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [hsplit, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1), ih]; omega
    · rw [ih]; omega

private lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {k : ℕ}
    (ha : Fintype.card α = k) (hb : Fintype.card β = k) :
    Fintype.card (α ≃ β) = Nat.factorial k := by
  have ea : α ≃ Fin k := Fintype.equivFinOfCardEq ha
  have eb : β ≃ Fin k := Fintype.equivFinOfCardEq hb
  have e : (α ≃ β) ≃ Equiv.Perm (Fin k) := Equiv.equivCongr ea eb
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

private lemma restrict_finpartition {s t : Finset ℕ} (hts : t ⊆ s) (P : Finpartition s) :
    ∃ Q : Finpartition t, Q.parts = (P.parts.image (· ∩ t)).erase ∅ := by
  refine ⟨Finpartition.ofErase (P.parts.image (· ∩ t)) ?_ ?_, rfl⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hX hY
    obtain ⟨A, hAP, rfl⟩ := hX
    obtain ⟨B, hBP, rfl⟩ := hY
    have hAB : A ≠ B := fun h => hne (by rw [h])
    exact (P.supIndep.pairwiseDisjoint hAP hBP hAB).mono Finset.inter_subset_left
      Finset.inter_subset_left
  · ext x
    simp only [Finset.mem_sup, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨A, _, rfl⟩, hx⟩
      exact (Finset.mem_inter.mp hx).2
    · intro hxt
      obtain ⟨A, hAP, hxA⟩ := P.exists_mem (hts hxt)
      exact ⟨A ∩ t, ⟨A, hAP, rfl⟩, Finset.mem_inter.mpr ⟨hxA, hxt⟩⟩

private lemma a124418_eq_factorial_mul_T (n k : ℕ) :
    a124418 n k = Nat.factorial k * T n k := by
  set I := Finset.Icc 1 n
  set E := I.filter (fun x => x % 2 = 0)
  set O := I.filter (fun x => x % 2 = 1)
  have hEs : E ⊆ I := Finset.filter_subset _ _
  have hOs : O ⊆ I := Finset.filter_subset _ _
  have hdisjEO : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro x hxE hxO
    have h0 := (Finset.mem_filter.mp hxE).2
    have h1 := (Finset.mem_filter.mp hxO).2
    omega
  have hunionEO : E ∪ O = I := by
    ext x
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  let Dom := { P : Finpartition I // (P.parts.filter isMixed).card = k }
  let Cod := Σ (PE : Finpartition E) (ME : PE.parts.powersetCard k)
      (PO : Finpartition O) (MO : PO.parts.powersetCard k), (↥ME.1 ≃ ↥MO.1)
  have hDom : Fintype.card Dom = a124418 n k := by
    unfold a124418
    exact Fintype.card_subtype _
  have hCod : Fintype.card Cod = Nat.factorial k * T n k := by
    have hinner : ∀ (PE : Finpartition E) (ME : PE.parts.powersetCard k)
        (PO : Finpartition O) (MO : PO.parts.powersetCard k),
        Fintype.card (↥ME.1 ≃ ↥MO.1) = Nat.factorial k := by
      intro PE ME PO MO
      have hMEc : Fintype.card ↥ME.1 = k := by
        rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp ME.2).2
      have hMOc : Fintype.card ↥MO.1 = k := by
        rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp MO.2).2
      exact card_equiv_of_card_eq hMEc hMOc
    have hstep1 : ∀ PE : Finpartition E,
        Fintype.card (Σ (ME : PE.parts.powersetCard k) (PO : Finpartition O)
          (MO : PO.parts.powersetCard k), ↥ME.1 ≃ ↥MO.1) =
        (PE.parts.powersetCard k).card * (a049020 O.card k * Nat.factorial k) := by
      intro PE
      rw [Fintype.card_sigma]
      have hstep2 : ∀ ME : PE.parts.powersetCard k,
          Fintype.card (Σ (PO : Finpartition O) (MO : PO.parts.powersetCard k), ↥ME.1 ≃ ↥MO.1) =
          a049020 O.card k * Nat.factorial k := by
        intro ME
        rw [Fintype.card_sigma]
        have hstep3 : ∀ PO : Finpartition O,
            Fintype.card (Σ (MO : PO.parts.powersetCard k), ↥ME.1 ≃ ↥MO.1) =
            (PO.parts.powersetCard k).card * Nat.factorial k := by
          intro PO
          rw [Fintype.card_sigma]
          simp_rw [hinner PE ME PO]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        simp_rw [hstep3]
        rw [← Finset.sum_mul, card_marked_partitions O k]
      simp_rw [hstep2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    dsimp only [Cod]
    rw [Fintype.card_sigma]
    simp_rw [hstep1]
    rw [← Finset.sum_mul, card_marked_partitions E k, card_even_Icc n, card_odd_Icc n]
    unfold T
    ring
  rw [← hDom, ← hCod]
  have hisMixed_iff : ∀ {B : Finset ℕ}, B ⊆ I →
      (isMixed B ↔ (B ∩ E).Nonempty ∧ (B ∩ O).Nonempty) := by
    intro B hBI
    unfold isMixed
    constructor
    · rintro ⟨⟨x, hxB, hx0⟩, ⟨y, hyB, hy1⟩⟩
      exact ⟨⟨x, Finset.mem_inter.mpr ⟨hxB, Finset.mem_filter.mpr ⟨hBI hxB, hx0⟩⟩⟩,
        ⟨y, Finset.mem_inter.mpr ⟨hyB, Finset.mem_filter.mpr ⟨hBI hyB, hy1⟩⟩⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      rw [Finset.mem_inter] at hx hy
      exact ⟨⟨x, hx.1, (Finset.mem_filter.mp hx.2).2⟩, ⟨y, hy.1, (Finset.mem_filter.mp hy.2).2⟩⟩
  have hB_split : ∀ {B : Finset ℕ}, B ⊆ I → (B ∩ E) ∪ (B ∩ O) = B := by
    intro B hBI
    rw [← Finset.inter_union_distrib_left, hunionEO, Finset.inter_eq_left.mpr hBI]
  -- Define forward and inverse maps between Dom and Cod
  let toCod : Dom → Cod := fun ⟨P, hP⟩ =>
    let PE : Finpartition E := Finpartition.ofErase (P.parts.image (· ∩ E))
      (by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hne
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hX hY
        obtain ⟨A, hAP, rfl⟩ := hX
        obtain ⟨B, hBP, rfl⟩ := hY
        exact (P.supIndep.pairwiseDisjoint hAP hBP (fun h => hne (by rw [h]))).mono
          Finset.inter_subset_left Finset.inter_subset_left)
      (by
        ext x; simp only [Finset.mem_sup, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨A, _, rfl⟩, hx⟩; exact (Finset.mem_inter.mp hx).2
        · intro hxE
          obtain ⟨A, hAP, hxA⟩ := P.exists_mem (hEs hxE)
          exact ⟨A ∩ E, ⟨A, hAP, rfl⟩, Finset.mem_inter.mpr ⟨hxA, hxE⟩⟩)
    let PO : Finpartition O := Finpartition.ofErase (P.parts.image (· ∩ O))
      (by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hne
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hX hY
        obtain ⟨A, hAP, rfl⟩ := hX
        obtain ⟨B, hBP, rfl⟩ := hY
        exact (P.supIndep.pairwiseDisjoint hAP hBP (fun h => hne (by rw [h]))).mono
          Finset.inter_subset_left Finset.inter_subset_left)
      (by
        ext x; simp only [Finset.mem_sup, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨A, _, rfl⟩, hx⟩; exact (Finset.mem_inter.mp hx).2
        · intro hxO
          obtain ⟨A, hAP, hxA⟩ := P.exists_mem (hOs hxO)
          exact ⟨A ∩ O, ⟨A, hAP, rfl⟩, Finset.mem_inter.mpr ⟨hxA, hxO⟩⟩)
    let Mix := P.parts.filter isMixed
    let ME := Mix.image (· ∩ E)
    let MO := Mix.image (· ∩ O)
    have hinjE : Set.InjOn (· ∩ E) (Mix : Set (Finset ℕ)) := by
      intro A hA B hB hEq
      dsimp only at hEq
      simp only [Mix, Finset.mem_coe, Finset.mem_filter] at hA hB
      have hne : (A ∩ E).Nonempty := ((hisMixed_iff (P.le hA.1)).mp hA.2).1
      obtain ⟨x, hx⟩ := hne
      have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
      rw [hEq] at hx
      have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
      by_contra hneAB
      exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hA.1 hB.1 hneAB) hxA hxB
    have hinjO : Set.InjOn (· ∩ O) (Mix : Set (Finset ℕ)) := by
      intro A hA B hB hEq
      dsimp only at hEq
      simp only [Mix, Finset.mem_coe, Finset.mem_filter] at hA hB
      have hne : (A ∩ O).Nonempty := ((hisMixed_iff (P.le hA.1)).mp hA.2).2
      obtain ⟨x, hx⟩ := hne
      have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
      rw [hEq] at hx
      have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
      by_contra hneAB
      exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hA.1 hB.1 hneAB) hxA hxB
    have hME_mem : ME ∈ PE.parts.powersetCard k := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro X hX
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
        have hAP := (Finset.mem_filter.mp hA).1
        have hAmix := (Finset.mem_filter.mp hA).2
        have hne : A ∩ E ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ((hisMixed_iff (P.le hAP)).mp hAmix).1
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hAP⟩
      · rw [Finset.card_image_of_injOn hinjE, hP]
    have hMO_mem : MO ∈ PO.parts.powersetCard k := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro X hX
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
        have hAP := (Finset.mem_filter.mp hA).1
        have hAmix := (Finset.mem_filter.mp hA).2
        have hne : A ∩ O ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ((hisMixed_iff (P.le hAP)).mp hAmix).2
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hAP⟩
      · rw [Finset.card_image_of_injOn hinjO, hP]
    let e : ↥ME ≃ ↥MO :=
      { toFun := fun a =>
          let B := Classical.choose (Finset.mem_image.mp a.2)
          have hB := Classical.choose_spec (Finset.mem_image.mp a.2)
          ⟨B ∩ O, Finset.mem_image_of_mem _ hB.1⟩
        invFun := fun b =>
          let B := Classical.choose (Finset.mem_image.mp b.2)
          have hB := Classical.choose_spec (Finset.mem_image.mp b.2)
          ⟨B ∩ E, Finset.mem_image_of_mem _ hB.1⟩
        left_inv := fun a => by
          apply Subtype.ext
          dsimp only
          set B₁ := Classical.choose (Finset.mem_image.mp a.2)
          have hB₁ := Classical.choose_spec (Finset.mem_image.mp a.2)
          set B₂ := Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem (· ∩ O) hB₁.1))
          have hB₂ := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (· ∩ O) hB₁.1))
          have hBeq : B₂ = B₁ := hinjO hB₂.1 hB₁.1 hB₂.2
          rw [hBeq, hB₁.2]
        right_inv := fun b => by
          apply Subtype.ext
          dsimp only
          set B₁ := Classical.choose (Finset.mem_image.mp b.2)
          have hB₁ := Classical.choose_spec (Finset.mem_image.mp b.2)
          set B₂ := Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem (· ∩ E) hB₁.1))
          have hB₂ := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (· ∩ E) hB₁.1))
          have hBeq : B₂ = B₁ := hinjE hB₂.1 hB₁.1 hB₂.2
          rw [hBeq, hB₁.2] }
    ⟨PE, ⟨ME, hME_mem⟩, PO, ⟨MO, hMO_mem⟩, e⟩
  let ofCod : Cod → Dom := fun ⟨PE, ⟨ME, hME⟩, PO, ⟨MO, hMO⟩, e⟩ =>
    have hME_sub : ME ⊆ PE.parts := (Finset.mem_powersetCard.mp hME).1
    have hME_card : ME.card = k := (Finset.mem_powersetCard.mp hME).2
    have hMO_sub : MO ⊆ PO.parts := (Finset.mem_powersetCard.mp hMO).1
    let paired : Finset (Finset ℕ) := ME.attach.image (fun a => a.1 ∪ (e a).1)
    let pts : Finset (Finset ℕ) := (PE.parts \ ME) ∪ (PO.parts \ MO) ∪ paired
    have hsubE : ∀ A ∈ PE.parts, A ⊆ E := fun A hA => PE.le hA
    have hsubO : ∀ B ∈ PO.parts, B ⊆ O := fun B hB => PO.le hB
    have hdisj_AB : ∀ A ∈ PE.parts, ∀ B ∈ PO.parts, Disjoint A B :=
      fun A hA B hB => hdisjEO.mono (hsubE A hA) (hsubO B hB)
    have hP_indep : pts.SupIndep id := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro X hX Y hY hneXY
      dsimp only [Function.onFun, id_eq]
      simp only [pts, paired, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hX hY
      rcases hX with (⟨hXP, hXnot⟩ | ⟨hXP, hXnot⟩) | ⟨A₁, hA₁, rfl⟩ <;>
        rcases hY with (⟨hYP, hYnot⟩ | ⟨hYP, hYnot⟩) | ⟨A₂, hA₂, rfl⟩
      · exact PE.supIndep.pairwiseDisjoint hXP hYP hneXY
      · exact hdisj_AB X hXP Y hYP
      · exact Finset.disjoint_union_right.mpr
          ⟨PE.supIndep.pairwiseDisjoint hXP (hME_sub hA₂) (fun h => hXnot (h ▸ hA₂)),
           hdisj_AB X hXP (e ⟨A₂, hA₂⟩).1 (hMO_sub (e ⟨A₂, hA₂⟩).2)⟩
      · exact (hdisj_AB Y hYP X hXP).symm
      · exact PO.supIndep.pairwiseDisjoint hXP hYP hneXY
      · exact Finset.disjoint_union_right.mpr
          ⟨(hdisj_AB A₂ (hME_sub hA₂) X hXP).symm,
           PO.supIndep.pairwiseDisjoint hXP (hMO_sub (e ⟨A₂, hA₂⟩).2)
             (fun h => hXnot (h ▸ (e ⟨A₂, hA₂⟩).2))⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨PE.supIndep.pairwiseDisjoint (hME_sub hA₁) hYP (fun h => hYnot (h ▸ hA₁)),
           (hdisj_AB Y hYP (e ⟨A₁, hA₁⟩).1 (hMO_sub (e ⟨A₁, hA₁⟩).2)).symm⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨hdisj_AB A₁ (hME_sub hA₁) Y hYP,
           PO.supIndep.pairwiseDisjoint (hMO_sub (e ⟨A₁, hA₁⟩).2) hYP
             (fun h => hYnot (h ▸ (e ⟨A₁, hA₁⟩).2))⟩
      · have hneA : (⟨A₁, hA₁⟩ : ↥ME) ≠ ⟨A₂, hA₂⟩ := fun h => hneXY (by cases h; rfl)
        have hneA' : A₁ ≠ A₂ := fun h => hneA (Subtype.ext h)
        have hneB' : (e ⟨A₁, hA₁⟩).1 ≠ (e ⟨A₂, hA₂⟩).1 := fun h =>
          hneA (e.injective (Subtype.ext h))
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨PE.supIndep.pairwiseDisjoint (hME_sub hA₁) (hME_sub hA₂) hneA',
             hdisj_AB A₁ (hME_sub hA₁) (e ⟨A₂, hA₂⟩).1 (hMO_sub (e ⟨A₂, hA₂⟩).2)⟩,
           Finset.disjoint_union_right.mpr
            ⟨(hdisj_AB A₂ (hME_sub hA₂) (e ⟨A₁, hA₁⟩).1 (hMO_sub (e ⟨A₁, hA₁⟩).2)).symm,
             PO.supIndep.pairwiseDisjoint (hMO_sub (e ⟨A₁, hA₁⟩).2) (hMO_sub (e ⟨A₂, hA₂⟩).2) hneB'⟩⟩
    have hP_sup : pts.sup id = I := by
      ext x
      simp only [pts, paired, Finset.mem_sup, id_eq, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨X, (⟨hXP, _⟩ | ⟨hXP, _⟩) | ⟨A, hA, rfl⟩, hxX⟩
        · exact hEs (hsubE X hXP hxX)
        · exact hOs (hsubO X hXP hxX)
        · rcases Finset.mem_union.mp hxX with hxA | hxB
          · exact hEs (hsubE A (hME_sub hA) hxA)
          · exact hOs (hsubO (e ⟨A, hA⟩).1 (hMO_sub (e ⟨A, hA⟩).2) hxB)
      · intro hxI
        rw [← hunionEO, Finset.mem_union] at hxI
        rcases hxI with hxE | hxO
        · obtain ⟨A, hAP, hxA⟩ := PE.exists_mem hxE
          by_cases hAM : A ∈ ME
          · exact ⟨A ∪ (e ⟨A, hAM⟩).1, Or.inr ⟨A, hAM, rfl⟩, Finset.mem_union_left _ hxA⟩
          · exact ⟨A, Or.inl (Or.inl ⟨hAP, hAM⟩), hxA⟩
        · obtain ⟨B, hBP, hxB⟩ := PO.exists_mem hxO
          by_cases hBM : B ∈ MO
          · set a := e.symm ⟨B, hBM⟩
            have hea : (e a).1 = B := by simp [a]
            refine ⟨a.1 ∪ (e a).1, Or.inr ⟨a.1, a.2, rfl⟩, ?_⟩
            rw [hea]
            exact Finset.mem_union_right _ hxB
          · exact ⟨B, Or.inl (Or.inr ⟨hBP, hBM⟩), hxB⟩
    have hP_bot : (⊥ : Finset ℕ) ∉ pts := by
      simp only [pts, paired, bot_eq_empty, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rintro ((⟨hP, _⟩ | ⟨hP, _⟩) | ⟨A, hA, hemp⟩)
      · exact PE.bot_notMem hP
      · exact PO.bot_notMem hP
      · exact PE.ne_bot (hME_sub hA) (Finset.union_eq_empty.mp hemp).1
    let P : Finpartition I := ⟨pts, hP_indep, hP_sup, hP_bot⟩
    have hmixed : P.parts.filter isMixed = paired := by
      ext X
      simp only [P, pts, paired, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨(⟨hXP, _⟩ | ⟨hXP, _⟩) | ⟨A, hA, rfl⟩, hmix⟩
        · exfalso
          obtain ⟨y, hyX, hy1⟩ := hmix.2
          have hyE := hsubE X hXP hyX
          have hy0 := (Finset.mem_filter.mp hyE).2
          omega
        · exfalso
          obtain ⟨x, hxX, hx0⟩ := hmix.1
          have hxO := hsubO X hXP hxX
          have hx1 := (Finset.mem_filter.mp hxO).2
          omega
        · exact ⟨A, hA, rfl⟩
      · rintro ⟨A, hA, rfl⟩
        refine ⟨Or.inr ⟨A, hA, rfl⟩, ?_⟩
        have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (PE.ne_bot (hME_sub hA))
        have hBne : (e ⟨A, hA⟩).1.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (PO.ne_bot (hMO_sub (e ⟨A, hA⟩).2))
        obtain ⟨x, hx⟩ := hAne
        obtain ⟨y, hy⟩ := hBne
        exact ⟨⟨x, Finset.mem_union_left _ hx, (Finset.mem_filter.mp (hsubE A (hME_sub hA) hx)).2⟩,
          ⟨y, Finset.mem_union_right _ hy,
            (Finset.mem_filter.mp (hsubO _ (hMO_sub (e ⟨A, hA⟩).2) hy)).2⟩⟩
    have hpaired_card : paired.card = k := by
      have hinj : Function.Injective (fun a : ↥ME => a.1 ∪ (e a).1) := by
        intro a₁ a₂ heq
        apply Subtype.ext
        have h1 : (a₁.1 ∪ (e a₁).1) ∩ E = a₁.1 := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hsubE a₁.1 (hME_sub a₁.2)),
            Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO _ (hMO_sub (e a₁).2))),
            Finset.union_empty]
        have h2 : (a₂.1 ∪ (e a₂).1) ∩ E = a₂.1 := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hsubE a₂.1 (hME_sub a₂.2)),
            Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO _ (hMO_sub (e a₂).2))),
            Finset.union_empty]
        dsimp only at heq
        rw [← h1, heq, h2]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hME_card]
    ⟨P, by rw [hmixed, hpaired_card]⟩
  refine Fintype.card_congr ⟨toCod, ofCod, ?_, ?_⟩
  · rintro ⟨P, hP⟩
    apply Subtype.ext
    ext B
    simp only [ofCod, toCod, Finpartition.ofErase_parts, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_erase,
      Finset.mem_filter]
    constructor
    · rintro ((⟨⟨hBne, ⟨A, hAP, rfl⟩⟩, hnotmix⟩ | ⟨⟨hBne, ⟨A, hAP, rfl⟩⟩, hnotmix⟩) |
        ⟨X, ⟨A, ⟨hAP, hAmix⟩, rfl⟩, rfl⟩)
      · have hAO : A ∩ O = ∅ := by
          by_contra hne
          have hmixA : isMixed A := (hisMixed_iff (P.le hAP)).mpr
            ⟨Finset.nonempty_iff_ne_empty.mpr hBne, Finset.nonempty_iff_ne_empty.mpr hne⟩
          exact hnotmix ⟨A, ⟨hAP, hmixA⟩, rfl⟩
        have hAeq : A ∩ E = A := by
          have := hB_split (P.le hAP)
          rw [hAO, Finset.union_empty] at this
          exact this
        rw [hAeq]
        exact hAP
      · have hAE : A ∩ E = ∅ := by
          by_contra hne
          have hmixA : isMixed A := (hisMixed_iff (P.le hAP)).mpr
            ⟨Finset.nonempty_iff_ne_empty.mpr hne, Finset.nonempty_iff_ne_empty.mpr hBne⟩
          exact hnotmix ⟨A, ⟨hAP, hmixA⟩, rfl⟩
        have hAeq : A ∩ O = A := by
          have := hB_split (P.le hAP)
          rw [hAE, Finset.empty_union] at this
          exact this
        rw [hAeq]
        exact hAP
      · simp only [Equiv.coe_fn_mk]
        generalize_proofs hp
        have hspec := Classical.choose_spec hp
        have hB'P : Classical.choose hp ∈ P.parts := hspec.1.1
        have hB'eq : Classical.choose hp = A := by
          have hne : (A ∩ E).Nonempty := ((hisMixed_iff (P.le hAP)).mp hAmix).1
          obtain ⟨x, hx⟩ := hne
          have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
          have h2 : Classical.choose hp ∩ E = A ∩ E := hspec.2
          rw [← h2] at hx
          have hxB' : x ∈ Classical.choose hp := (Finset.mem_inter.mp hx).1
          by_contra hneBA
          exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hB'P hAP hneBA) hxB' hxA
        rw [hB'eq, hB_split (P.le hAP)]
        exact hAP
    · intro hBP
      by_cases hmix : isMixed B
      · refine Or.inr ⟨B ∩ E, ⟨B, ⟨hBP, hmix⟩, rfl⟩, ?_⟩
        simp only [Equiv.coe_fn_mk]
        generalize_proofs hp
        have hspec := Classical.choose_spec hp
        have hB'P : Classical.choose hp ∈ P.parts := hspec.1.1
        have hB'eq : Classical.choose hp = B := by
          have hne : (B ∩ E).Nonempty := ((hisMixed_iff (P.le hBP)).mp hmix).1
          obtain ⟨x, hx⟩ := hne
          have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
          have h2 : Classical.choose hp ∩ E = B ∩ E := hspec.2
          rw [← h2] at hx
          have hxB' : x ∈ Classical.choose hp := (Finset.mem_inter.mp hx).1
          by_contra hneBB
          exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hB'P hBP hneBB) hxB' hxB
        rw [hB'eq]
        exact hB_split (P.le hBP)
      · have hneB : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hBP)
        have hnotboth := mt (hisMixed_iff (P.le hBP)).mpr hmix
        by_cases hBE : (B ∩ E).Nonempty
        · have hBO : B ∩ O = ∅ := by
            by_contra hne
            exact hnotboth ⟨hBE, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have hBeq : B ∩ E = B := by
            have := hB_split (P.le hBP); rw [hBO, Finset.union_empty] at this; exact this
          refine Or.inl (Or.inl ⟨⟨P.ne_bot hBP, ⟨B, hBP, hBeq⟩⟩, ?_⟩)
          rintro ⟨A, ⟨hAP, hAmix⟩, hAE⟩
          obtain ⟨x, hx⟩ := hBE
          have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
          rw [← hAE] at hxB
          have hxA : x ∈ A := (Finset.mem_inter.mp hxB).1
          have hAB : A = B := by
            by_contra hneAB
            exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hAP hBP hneAB) hxA
              (Finset.mem_inter.mp hx).1
          exact hmix (hAB ▸ hAmix)
        · have hBE0 : B ∩ E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBE
          have hBeq : B ∩ O = B := by
            have := hB_split (P.le hBP); rw [hBE0, Finset.empty_union] at this; exact this
          have hBO : (B ∩ O).Nonempty := hBeq.symm ▸ hneB
          refine Or.inl (Or.inr ⟨⟨P.ne_bot hBP, ⟨B, hBP, hBeq⟩⟩, ?_⟩)
          rintro ⟨A, ⟨hAP, hAmix⟩, hAO⟩
          obtain ⟨x, hx⟩ := hBO
          have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
          rw [← hAO] at hxB
          have hxA : x ∈ A := (Finset.mem_inter.mp hxB).1
          have hAB : A = B := by
            by_contra hneAB
            exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hAP hBP hneAB) hxA
              (Finset.mem_inter.mp hx).1
          exact hmix (hAB ▸ hAmix)
  · rintro ⟨PE, ⟨ME, hME⟩, PO, ⟨MO, hMO⟩, e⟩
    have hME_sub : ME ⊆ PE.parts := (Finset.mem_powersetCard.mp hME).1
    have hMO_sub : MO ⊆ PO.parts := (Finset.mem_powersetCard.mp hMO).1
    have hsubE : ∀ A ∈ PE.parts, A ⊆ E := fun A hA => PE.le hA
    have hsubO : ∀ B ∈ PO.parts, B ⊆ O := fun B hB => PO.le hB
    set P := (ofCod ⟨PE, ⟨ME, hME⟩, PO, ⟨MO, hMO⟩, e⟩).1
    set res := toCod (ofCod ⟨PE, ⟨ME, hME⟩, PO, ⟨MO, hMO⟩, e⟩)
    have hP_parts : P.parts = (PE.parts \ ME) ∪ (PO.parts \ MO) ∪
        ME.attach.image (fun a => a.1 ∪ (e a).1) := rfl
    have hPE_eq : res.1 = PE := by
      ext A
      change A ∈ (P.parts.image (· ∩ E)).erase ∅ ↔ A ∈ PE.parts
      simp only [hP_parts, Finset.mem_erase, Finset.mem_image, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hAne, X, (⟨hXP, _⟩ | ⟨hXP, _⟩) | ⟨Y, hYM, rfl⟩, rfl⟩
        · rw [Finset.inter_eq_left.mpr (hsubE X hXP)]
          exact hXP
        · exfalso
          exact hAne (Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO X hXP)))
        · have heq : (Y ∪ (e ⟨Y, hYM⟩).1) ∩ E = Y := by
            rw [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr (hsubE Y (hME_sub hYM)),
              Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO _ (hMO_sub (e ⟨Y, hYM⟩).2))),
              Finset.union_empty]
          rw [heq]
          exact hME_sub hYM
      · intro hAP
        refine ⟨PE.ne_bot hAP, ?_⟩
        by_cases hAM : A ∈ ME
        · refine ⟨A ∪ (e ⟨A, hAM⟩).1, Or.inr ⟨A, hAM, rfl⟩, ?_⟩
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hsubE A hAP),
            Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO _ (hMO_sub (e ⟨A, hAM⟩).2))),
            Finset.union_empty]
        · exact ⟨A, Or.inl (Or.inl ⟨hAP, hAM⟩), Finset.inter_eq_left.mpr (hsubE A hAP)⟩
    have hPO_eq : res.2.2.1 = PO := by
      ext B
      change B ∈ (P.parts.image (· ∩ O)).erase ∅ ↔ B ∈ PO.parts
      simp only [hP_parts, Finset.mem_erase, Finset.mem_image, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hBne, X, (⟨hXP, _⟩ | ⟨hXP, _⟩) | ⟨Y, hYM, rfl⟩, rfl⟩
        · exfalso
          exact hBne (Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.mono_left (hsubE X hXP)))
        · rw [Finset.inter_eq_left.mpr (hsubO X hXP)]
          exact hXP
        · have heq : (Y ∪ (e ⟨Y, hYM⟩).1) ∩ O = (e ⟨Y, hYM⟩).1 := by
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.mono_left (hsubE Y (hME_sub hYM))),
              Finset.inter_eq_left.mpr (hsubO _ (hMO_sub (e ⟨Y, hYM⟩).2)),
              Finset.empty_union]
          rw [heq]
          exact hMO_sub (e ⟨Y, hYM⟩).2
      · intro hBP
        refine ⟨PO.ne_bot hBP, ?_⟩
        by_cases hBM : B ∈ MO
        · set a := e.symm ⟨B, hBM⟩
          have hea : (e a).1 = B := by simp [a]
          refine ⟨a.1 ∪ (e a).1, Or.inr ⟨a.1, a.2, rfl⟩, ?_⟩
          rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.mono_left (hsubE a.1 (hME_sub a.2))),
            hea, Finset.inter_eq_left.mpr (hsubO B hBP), Finset.empty_union]
        · exact ⟨B, Or.inl (Or.inr ⟨hBP, hBM⟩), Finset.inter_eq_left.mpr (hsubO B hBP)⟩
    have hP_mixed : P.parts.filter isMixed = ME.attach.image (fun a => a.1 ∪ (e a).1) := by
      ext X
      simp only [hP_parts, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨(⟨hXP, _⟩ | ⟨hXP, _⟩) | ⟨A, hA, rfl⟩, hmix⟩
        · exfalso
          obtain ⟨y, hyX, hy1⟩ := hmix.2
          have hy0 := (Finset.mem_filter.mp (hsubE X hXP hyX)).2; omega
        · exfalso
          obtain ⟨x, hxX, hx0⟩ := hmix.1
          have hx1 := (Finset.mem_filter.mp (hsubO X hXP hxX)).2; omega
        · exact ⟨A, hA, rfl⟩
      · rintro ⟨A, hA, rfl⟩
        refine ⟨Or.inr ⟨A, hA, rfl⟩, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (PE.ne_bot (hME_sub hA))
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (PO.ne_bot (hMO_sub (e ⟨A, hA⟩).2))
        exact ⟨⟨x, Finset.mem_union_left _ hx, (Finset.mem_filter.mp (hsubE A (hME_sub hA) hx)).2⟩,
          ⟨y, Finset.mem_union_right _ hy,
            (Finset.mem_filter.mp (hsubO _ (hMO_sub (e ⟨A, hA⟩).2) hy)).2⟩⟩
    have hME_eq : res.2.1.1 = ME := by
      change (P.parts.filter isMixed).image (· ∩ E) = ME
      rw [hP_mixed]
      ext A
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨Y, hYM, rfl⟩, rfl⟩
        have heq : (Y ∪ (e ⟨Y, hYM⟩).1) ∩ E = Y := by
          rw [Finset.union_inter_distrib_right,
            Finset.inter_eq_left.mpr (hsubE Y (hME_sub hYM)),
            Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO _ (hMO_sub (e ⟨Y, hYM⟩).2))),
            Finset.union_empty]
        rw [heq]; exact hYM
      · intro hAM
        refine ⟨A ∪ (e ⟨A, hAM⟩).1, ⟨A, hAM, rfl⟩, ?_⟩
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hsubE A (hME_sub hAM)),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO _ (hMO_sub (e ⟨A, hAM⟩).2))),
          Finset.union_empty]
    have hMO_eq : res.2.2.2.1.1 = MO := by
      change (P.parts.filter isMixed).image (· ∩ O) = MO
      rw [hP_mixed]
      ext B
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨Y, hYM, rfl⟩, rfl⟩
        have heq : (Y ∪ (e ⟨Y, hYM⟩).1) ∩ O = (e ⟨Y, hYM⟩).1 := by
          rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.mono_left (hsubE Y (hME_sub hYM))),
            Finset.inter_eq_left.mpr (hsubO _ (hMO_sub (e ⟨Y, hYM⟩).2)),
            Finset.empty_union]
        rw [heq]; exact (e ⟨Y, hYM⟩).2
      · intro hBM
        set a := e.symm ⟨B, hBM⟩
        have hea : (e a).1 = B := by simp [a]
        refine ⟨a.1 ∪ (e a).1, ⟨a.1, a.2, rfl⟩, ?_⟩
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.mono_left (hsubE a.1 (hME_sub a.2))),
          hea, Finset.inter_eq_left.mpr (hsubO B (hMO_sub hBM)), Finset.empty_union]
    have hres_fun : ∀ (a : ↥res.2.1.1) (a' : ↥ME), a.1 = a'.1 →
        (res.2.2.2.2 a).1 = (e a').1 := by
      intro a a' haeq
      change (Classical.choose (Finset.mem_image.mp a.2)) ∩ O = (e a').1
      set X := Classical.choose (Finset.mem_image.mp a.2)
      have hX := Classical.choose_spec (Finset.mem_image.mp a.2)
      have hXmem : X ∈ ME.attach.image (fun y => y.1 ∪ (e y).1) := hP_mixed ▸ hX.1
      rcases Finset.mem_image.mp hXmem with ⟨y, _, hyX⟩
      have hXE : (y.1 ∪ (e y).1) ∩ E = y.1 := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hsubE y.1 (hME_sub y.2)),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.symm.mono_left (hsubO _ (hMO_sub (e y).2))),
          Finset.union_empty]
      have hXO : (y.1 ∪ (e y).1) ∩ O = (e y).1 := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisjEO.mono_left (hsubE y.1 (hME_sub y.2))),
          Finset.inter_eq_left.mpr (hsubO _ (hMO_sub (e y).2)), Finset.empty_union]
      have hya : y = a' := Subtype.ext (by rw [← hXE, hyX, hX.2, haeq])
      change X ∩ O = (e a').1
      rw [← hyX, hXO, hya]
    rcases res with ⟨PE', ⟨ME', hME'⟩, PO', ⟨MO', hMO'⟩, e'⟩
    dsimp only at hPE_eq hPO_eq hME_eq hMO_eq hres_fun
    subst hPE_eq hPO_eq hME_eq hMO_eq
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq ?_)))))))
    apply Equiv.ext
    intro a
    apply Subtype.ext
    exact hres_fun a a rfl

end OMA.S_oeis_a124526.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a124526.main := by
  intro n k _
  exact OMA.S_oeis_a124526.Proof.a124418_eq_factorial_mul_T n k
