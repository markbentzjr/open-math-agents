import OMAStatements.S_mo_113848

namespace OMA.P113848

open OMA.S_mo_113848

theorem fin_dir (X : Type) [Finite X] : AntichainsComplete X := by
  intro Q _
  let M : Set (Set X) := ⋃₀ Q
  refine ⟨{b | Maximal (· ∈ M) b}, ?_, ?_, ?_⟩
  · intro b hb b' hb' hne hle
    exact hne (le_antisymm hle (hb.2 hb'.1 hle))
  · intro C hC c hc
    have hcM : c ∈ M := Set.mem_sUnion.2 ⟨C, hC, hc⟩
    obtain ⟨b, hcb, hb⟩ := (Set.toFinite M).exists_le_maximal hcM
    exact ⟨b, hb, hcb⟩
  · intro U _ hU a ha
    obtain ⟨C, hC, haC⟩ := Set.mem_sUnion.1 ha.1
    exact hU C hC a haC

theorem inf_dir (X : Type) [Infinite X] : ¬ AntichainsComplete X := by
  intro H
  obtain ⟨A, hA, hub, hleast⟩ := H {C | ∃ R : Set X, R.Finite ∧ C = {R}} (by
    rintro C ⟨R, _, rfl⟩
    exact IsAntichain.singleton)
  obtain ⟨a, ha, -⟩ := hub {∅} ⟨∅, Set.finite_empty, rfl⟩ ∅ rfl
  have hainf : a.Infinite := by
    intro hfin
    obtain ⟨z, hz⟩ := hfin.infinite_compl.nonempty
    obtain ⟨a', ha', hsub⟩ := hub {insert z a} ⟨insert z a, hfin.insert z, rfl⟩ (insert z a) rfl
    by_cases h : a = a'
    · subst h
      exact hz (hsub (Set.mem_insert z a))
    · exact hA ha ha' h (fun x hx => hsub (Set.mem_insert_of_mem z hx))
  have hV : IsAntichain (· ⊆ ·) {S : Set X | ∃ x ∈ a, S = {x}ᶜ} := by
    rintro S ⟨x, _, rfl⟩ T ⟨y, _, rfl⟩ hne hle
    have hxy : x ≠ y := by
      rintro rfl
      exact hne rfl
    have := hle (show y ∈ ({x}ᶜ : Set X) from fun h => hxy (h.symm))
    exact this rfl
  have hVub : ∀ C ∈ {C : Set (Set X) | ∃ R : Set X, R.Finite ∧ C = {R}},
      AcLE C {S : Set X | ∃ x ∈ a, S = {x}ᶜ} := by
    rintro C ⟨R, hR, rfl⟩ c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    obtain ⟨x, hxa, hxR⟩ := (hainf.sdiff hR).nonempty
    refine ⟨{x}ᶜ, ⟨x, hxa, rfl⟩, ?_⟩
    intro y hy hyx
    rw [Set.mem_singleton_iff] at hyx
    subst hyx
    exact hxR hy
  obtain ⟨S, ⟨x, hxa, rfl⟩, hsub⟩ := hleast _ hV hVub a ha
  exact hsub hxa rfl

end OMA.P113848

open OMA.S_mo_113848 OMA.P113848 in
theorem OMA.solution : type_of% @OMA.S_mo_113848.main := by
  intro X
  constructor
  · intro H
    by_contra hX
    rw [not_finite_iff_infinite] at hX
    exact inf_dir X H
  · intro hX
    exact fin_dir X
