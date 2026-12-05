import OMAStatements.S_mo_19726
import Mathlib

open OMA.S_mo_19726

namespace OMA.P_mo_19726

lemma from_finite {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.Finite R M) : HomComparisonInjective R M := by
  classical
  intro ι _ directed N _ _ transition _ transition_comp i f pointwise
  have finite_stage (s : Finset M) :
      ∃ (j : ι) (hij : i ≤ j), ∀ x ∈ s, transition i j hij (f x) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i, le_rfl, by simp⟩
    | insert x s _ ih =>
      obtain ⟨j, hij, hj⟩ := ih
      obtain ⟨k, hik, hk⟩ := pointwise x
      obtain ⟨l, hjl, hkl⟩ := directed j k
      refine ⟨l, hij.trans hjl, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with hyx | hys
      · subst y
        rw [transition_comp i k l hik hkl (f x), hk, map_zero]
      · rw [transition_comp i j l hij hjl (f y), hj y hys, map_zero]
  obtain ⟨s, hs⟩ := hM.fg_top
  obtain ⟨j, hij, hj⟩ := finite_stage s
  refine ⟨j, hij, LinearMap.ker_eq_top.mp ?_⟩
  apply top_le_iff.mp
  rw [← hs]
  exact Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (hj x hx)

lemma to_finite {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (hM : HomComparisonInjective R M) : Module.Finite R M := by
  classical
  let K (s : Finset M) := Submodule.span R (s : Set M)
  let N (s : Finset M) := M ⧸ K s
  let map (s t : Finset M) (hst : s ≤ t) : N s →ₗ[R] N t :=
    Submodule.factor (Submodule.span_mono (show (s : Set M) ⊆ t from hst))
  have hdir (s t : Finset M) : ∃ u : Finset M, s ≤ u ∧ t ≤ u :=
    ⟨s ∪ t, Finset.subset_union_left, Finset.subset_union_right⟩
  have hid (s : Finset M) (x : N s) : map s s le_rfl x = x := by
    obtain ⟨y, rfl⟩ := (K s).mkQ_surjective x
    rfl
  have hcomp (s t u : Finset M) (hst : s ≤ t) (htu : t ≤ u) (x : N s) :
      map s u (hst.trans htu) x = map t u htu (map s t hst x) :=
    (Submodule.factor_comp_apply _ _ x).symm
  let f : M →ₗ[R] N ∅ := (K ∅).mkQ
  have hpoint (x : M) :
      ∃ s : Finset M, ∃ h : (∅ : Finset M) ≤ s, map ∅ s h (f x) = 0 := by
    refine ⟨{x}, Finset.empty_subset _, ?_⟩
    change (K {x}).mkQ x = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact Submodule.subset_span (by simp)
  obtain ⟨s, _, hzero⟩ := hM (Finset M) hdir N map hid hcomp ∅ f hpoint
  change (K s).mkQ = 0 at hzero
  refine ⟨⟨s, ?_⟩⟩
  have htop := LinearMap.ker_eq_top.mpr hzero
  rwa [Submodule.ker_mkQ] at htop

end OMA.P_mo_19726

open OMA.P_mo_19726

theorem OMA.solution : type_of% @OMA.S_mo_19726.main := by
  constructor
  · intro R M _ _ _
    exact ⟨to_finite, from_finite⟩
  · intro R _
    rw [isNoetherianRing_iff_ideal_fg]
    exact ⟨fun h I => Module.Finite.iff_fg.mp (to_finite (h I)),
      fun h I => from_finite (Module.Finite.iff_fg.mpr (h I))⟩
