import OMAStatements.S_mo_461340
import Mathlib

open Finset OMA.S_mo_461340

private lemma crosses_mono {n : ℕ} {s t : Finset (Cell n)} (hst : s ⊆ t)
    (h : crosses s) : crosses t := by
  obtain ⟨a, ha, b, hb, htop, hbottom, hp⟩ := h
  refine ⟨a, hst ha, b, hst hb, htop, hbottom, hp.mono ?_⟩
  rintro u v ⟨hu, hv, hne, hr, hc⟩
  exact ⟨hst hu, hst hv, hne, hr, hc⟩

private lemma crosses_iff_contains_minimal {n : ℕ} (s : Finset (Cell n)) :
    crosses s ↔ ∃ t ∈ minimalCrossings n, t ⊆ s := by
  classical
  constructor
  · intro hs
    obtain ⟨t, ht, hmin⟩ := (s.powerset.filter crosses).exists_min_image Finset.card
      ⟨s, by simp [hs]⟩
    have ⟨hts, htc⟩ := mem_filter.mp ht
    have hts' := mem_powerset.mp hts
    refine ⟨t, ?_, hts'⟩
    unfold minimalCrossings
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), htc, ?_⟩
    intro u hut huc
    have hus : u ∈ s.powerset.filter crosses :=
      mem_filter.mpr ⟨mem_powerset.mpr (hut.subset.trans hts'), huc⟩
    exact (not_lt_of_ge (hmin u hus)) (card_lt_card hut)
  · rintro ⟨t, ht, hts⟩
    have htc : crosses t := (mem_filter.mp ht).2.1
    exact crosses_mono hts htc

private lemma card_extensions (n k : ℕ) (u : Finset (Cell n)) :
    ((univ.powersetCard k).filter (u ⊆ ·)).card = completions n k u := by
  classical
  by_cases h : u.card ≤ k
  · rw [completions, if_pos h, Finset.card_filter_powersetCard_subset _ _ _ (subset_univ _) h]
    simp
  · rw [completions, if_neg h, Finset.card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    rw [mem_filter, mem_powersetCard] at hs
    exact h (hs.1.2 ▸ card_le_card hs.2)

theorem OMA.solution : type_of% @OMA.S_mo_461340.main := by
  classical
  intro n k
  let ext : Finset (Cell n) → Finset (Finset (Cell n)) :=
    fun u => (univ.powersetCard k).filter (u ⊆ ·)
  have hall : arrangements n k = (minimalCrossings n).biUnion ext := by
    ext s
    simp only [arrangements, ext, mem_filter, mem_biUnion, crosses_iff_contains_minimal]
    aesop
  rw [hall, inclusion_exclusion_card_biUnion]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  -- Each intersection of extension families fixes the union of the required cells.
  apply Finset.sum_congr rfl
  intro family _
  let t := family.val
  have htn := (mem_filter.mp family.property).2
  have hinter : t.inf' htn ext = ext (t.biUnion id) := by
    ext s
    rw [Finset.mem_inf']
    simp only [ext, mem_filter, Finset.biUnion_subset, id_eq]
    constructor
    · intro h
      obtain ⟨u, hu⟩ := htn
      exact ⟨(h u hu).1, fun v hv => (h v hv).2⟩
    · rintro ⟨hsize, hreq⟩ u hu
      exact ⟨hsize, hreq _ hu⟩
  rw [hinter]
  exact congrArg (fun x : ℕ => (-1 : ℤ) ^ (t.card + 1) * x) (card_extensions n k _)
