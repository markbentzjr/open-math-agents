import OMAStatements.S_mo_247560
import Mathlib

namespace OMA.P247560

open OMA.S_mo_247560

lemma two_images (t : TopologicalSpace Prop) (A : Set Prop) :
    A ∈ images t ↔ A.Nonempty := by
  letI := t
  constructor
  · rintro ⟨f, _, rfl⟩
    exact ⟨f True, True, rfl⟩
  · rintro ⟨p, hp⟩
    by_cases h : A = Set.univ
    · exact ⟨id, continuous_id, by simp [h]⟩
    · refine ⟨fun _ => p, continuous_const, ?_⟩
      rw [Set.range_const]
      ext q
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact hp
      · intro hq
        by_contra hn
        apply h
        ext r
        simp only [Set.mem_univ, iff_true]
        have : r = p ∨ r = q := by
          by_cases hr : r <;> by_cases ht : p <;> by_cases hu : q <;> simp_all
        rcases this with rfl | rfl <;> assumption

def anti : Set (Prop × Prop) := {z | z.1 ↔ ¬z.2}

lemma discrete_square : anti ∈ images (square (⊥ : TopologicalSpace Prop)) := by
  letI : TopologicalSpace Prop := ⊥
  letI : DiscreteTopology Prop := ⟨rfl⟩
  refine ⟨fun z => (z.1, ¬z.1), ?_, ?_⟩
  · change Continuous (fun z : Prop × Prop => (z.1, ¬z.1))
    exact continuous_of_discreteTopology
  ext ⟨p,q⟩
  constructor
  · rintro ⟨⟨r,s⟩, h⟩
    cases h
    change r ↔ ¬¬r
    tauto
  · intro h
    change p ↔ ¬q at h
    have e : (¬p) = q := propext (by tauto)
    exact ⟨(p,False), Prod.ext rfl e⟩

lemma sierpinski_square : anti ∉ images (square sierpinskiSpace) := by
  rintro ⟨f, hf, hr⟩
  have low (p : Prop) : p ⤳ False := by simp [specializes_iff_nhds]
  have below (z : Prop × Prop) : f z ⤳ f (False,False) :=
    ((low z.1).prod (low z.2)).map hf
  have h1 : (True,False) ∈ Set.range f := by rw [hr]; change True ↔ ¬False; tauto
  have h2 : (False,True) ∈ Set.range f := by rw [hr]; change False ↔ ¬True; tauto
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hfirst := (below b).fst
  have hsecond := (below a).snd
  rw [hb] at hfirst
  rw [ha] at hsecond
  have neg (p : Prop) (h : False ⤳ p) : ¬p := by
    rintro hp
    have := h.mem_open isOpen_singleton_true (show p ∈ ({True} : Set Prop) from propext ⟨fun _ => trivial, fun _ => hp⟩)
    simpa using this
  have hm : f (False,False) ∈ anti := hr ▸ Set.mem_range_self _
  exact neg _ hfirst (hm.mpr (neg _ hsecond))

theorem main : ∃ (X : Type) (t u : TopologicalSpace X),
    images t = images u ∧ images (square t) ≠ images (square u) := by
  refine ⟨Prop, ⊥, sierpinskiSpace, Set.ext fun A => (two_images _ A).trans (two_images _ A).symm, ?_⟩
  intro h
  exact sierpinski_square (h ▸ discrete_square)

end OMA.P247560

theorem OMA.solution : type_of% @OMA.S_mo_247560.main := OMA.P247560.main
