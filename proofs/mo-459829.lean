import OMAStatements.S_mo_459829

namespace OMA.P_mo_459829

open OMA.S_mo_459829

open CategoryTheory

theorem main :
    ∀ (R J ι : Type) [CommRing R] [SmallCategory J] (F : ι → J ⥤ ModuleCat R)
      (s : Finset J), (∀ j, ∃ k ∈ s, Nonempty (k ⟶ j)) →
      ∀ x : (j : J) → Π₀ i, (F i).obj j,
        (∀ j k (f : j ⟶ k) i, (F i).map f (x j i) = x k i) →
        ∃! y : Π₀ i, ModuleCat.sectionsSubmodule (F i),
          ∀ j i, (y i).1 j = x j i := by
  classical
  intro R J ι _ _ F s hs x hcomp
  let v (i : ι) : ModuleCat.sectionsSubmodule (F i) :=
    ⟨fun j => x j i, fun {j k} f => hcomp j k f i⟩
  let S := s.biUnion (fun j => (x j).support)
  have vanish (i : ι) (hi : i ∉ S) : v i = 0 := by
    apply Subtype.ext
    funext j
    obtain ⟨k, hk, ⟨f⟩⟩ := hs j
    have hz : x k i = 0 := by
      by_contra hn
      exact hi (Finset.mem_biUnion.mpr ⟨k, hk, DFinsupp.mem_support_iff.mpr hn⟩)
    change x j i = 0
    rw [← hcomp k j f i, hz]
    exact map_zero _
  let y : Π₀ i, ModuleCat.sectionsSubmodule (F i) :=
    ⟨v, Trunc.mk ⟨S.val, fun i => by
      by_cases h : i ∈ S
      · exact Or.inl h
      · exact Or.inr (vanish i h)⟩⟩
  refine ⟨y, fun _ _ => rfl, ?_⟩
  intro z hz
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  funext j
  exact hz j i

end OMA.P_mo_459829

theorem OMA.solution : type_of% @OMA.S_mo_459829.main := OMA.P_mo_459829.main
