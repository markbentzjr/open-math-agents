import OMAStatements.S_mo_365848


namespace Mo365848Proof

open Set Topology
open OMA.S_mo_365848

variable {X : Type*} [TopologicalSpace X]

theorem redundant_iff_few : FewIsolated X ↔ RedundantOpen X := by
  classical
  constructor
  · intro hf U hU
    by_contra hn
    have hn' : ∀ n, ¬ U n ⊆ ⋃ i : {i : ℕ // i ≠ n}, U i := fun n h => hn ⟨n, h⟩
    choose x hx hother using fun n => Set.not_subset.mp (hn' n)
    have heq (i j : ℕ) : x j ∈ U i ↔ j = i := by
      constructor
      · intro h
        by_contra hji
        exact hother j (mem_iUnion.mpr ⟨⟨i, Ne.symm hji⟩, h⟩)
      · intro hji
        subst j
        exact hx i
    have hinj : Function.Injective x := by
      intro i j hij
      exact ((heq i j).mp (hij ▸ hx i)).symm
    let A := range x
    let y (i : ℕ) : A := ⟨x i, mem_range_self i⟩
    have hy : Function.Injective y := fun _ _ h => hinj (congrArg Subtype.val h)
    apply (infinite_range_of_injective hy).mono _ (hf A)
    rintro _ ⟨i, rfl⟩
    refine isOpen_induced_iff.mpr ⟨U i, hU i, ?_⟩
    ext z
    obtain ⟨j, hj⟩ := z.property
    change z.val ∈ U i ↔ z ∈ ({y i} : Set A)
    rw [← hj, heq, mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (hj.symm.trans (congrArg x h)), fun h =>
      hinj (hj.trans (congrArg Subtype.val h))⟩
  · intro hr A
    by_contra hn
    let y := Set.Infinite.natEmbedding _ hn
    have ho (i : ℕ) : IsOpen ({(y i).val} : Set A) := (y i).property
    choose U hU hpre using fun i => isOpen_induced_iff.mp (ho i)
    obtain ⟨k, hk⟩ := hr U hU
    have hmem (i j : ℕ) : ((y j).val).val ∈ U i ↔ j = i := by
      change (y j).val ∈ Subtype.val ⁻¹' U i ↔ _
      rw [hpre i, mem_singleton_iff]
      exact ⟨fun h => y.injective (Subtype.ext h), fun h => congrArg (fun n => (y n).val) h⟩
    obtain ⟨⟨j, hj⟩, hm⟩ := mem_iUnion.mp (hk ((hmem k k).mpr rfl))
    exact hj ((hmem j k).mp hm).symm

theorem redundant_iff_no_embedding : RedundantOpen X ↔ ¬ ∃ f : ℕ → X, IsEmbedding f := by
  classical
  constructor
  · rintro hr ⟨f, hf⟩
    have ho (i : ℕ) : IsOpen ({i} : Set ℕ) := isOpen_discrete _
    choose U hU hpre using fun i => hf.isInducing.isOpen_iff.mp (ho i)
    obtain ⟨k, hk⟩ := hr U hU
    have hmem (i j : ℕ) : f j ∈ U i ↔ j = i := by
      change j ∈ f ⁻¹' U i ↔ _
      rw [hpre i, mem_singleton_iff]
    obtain ⟨⟨j, hj⟩, hm⟩ := mem_iUnion.mp (hk ((hmem k k).mpr rfl))
    exact hj ((hmem j k).mp hm).symm
  · intro hn U hU
    by_contra h
    have h' : ∀ n, ¬ U n ⊆ ⋃ i : {i : ℕ // i ≠ n}, U i := fun n hsub => h ⟨n, hsub⟩
    choose x hx hother using fun n => Set.not_subset.mp (h' n)
    have heq (i j : ℕ) : x j ∈ U i ↔ j = i := by
      constructor
      · intro hmem
        by_contra hji
        exact hother j (mem_iUnion.mpr ⟨⟨i, Ne.symm hji⟩, hmem⟩)
      · intro hji
        subst j
        exact hx i
    apply hn
    refine ⟨x, ⟨⟨?_⟩, ?_⟩⟩
    · ext s
      constructor
      · intro _
        refine isOpen_induced_iff.mpr ⟨⋃ i : s, U i, isOpen_iUnion (fun i => hU i), ?_⟩
        ext j
        change x j ∈ (⋃ i : s, U i) ↔ j ∈ s
        simp only [mem_iUnion, heq]
        exact ⟨fun ⟨i, hi⟩ => hi.symm ▸ i.property, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩
      · intro _
        exact isOpen_discrete _
    · intro i j hij
      exact ((heq i j).mp (hij ▸ hx i)).symm

end Mo365848Proof

theorem OMA.solution : type_of% @OMA.S_mo_365848.main := by
  intros
  exact ⟨Mo365848Proof.redundant_iff_few.trans Mo365848Proof.redundant_iff_no_embedding,
    Mo365848Proof.redundant_iff_few⟩
