import OMAStatements.S_oeis_a328179

open OMA.S_oeis_a328179

private theorem cover_exists (goldbach : StrongGoldbach) (n : ℕ) :
    ∃ s : Finset ℕ, Covers n s := by
  refine ⟨(Finset.range (2 * n + 1)).filter Nat.Prime, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro m hm hbound heven
    obtain ⟨p, q, hp, hq, hsum⟩ := goldbach m hm heven
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
      q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩, hsum⟩

private theorem minimum_cover (goldbach : StrongGoldbach) (n : ℕ) :
    ∃ s : Finset ℕ, Covers n s ∧ s.card = a n := by
  obtain ⟨s, hs⟩ := cover_exists goldbach n
  have feasible : ({k : ℕ | ∃ t : Finset ℕ, Covers n t ∧ t.card = k} : Set ℕ).Nonempty :=
    ⟨s.card, s, hs, rfl⟩
  exact Nat.sInf_mem feasible

theorem OMA.solution : type_of% @OMA.S_oeis_a328179.main := by
  intro goldbach
  constructor
  · intro n hn
    obtain ⟨s, hs, hcard⟩ := minimum_cover goldbach n
    have evenFour : Even (4 : ℕ) := ⟨2, rfl⟩
    obtain ⟨p, hp, _, _, _⟩ := hs.2 4 (le_refl 4) (by omega) evenFour
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨p, hp⟩
  · intro n _
    obtain ⟨s, hs, hcard⟩ := minimum_cover goldbach (n + 1)
    have hcover : Covers n s := by
      refine ⟨hs.1, ?_⟩
      intro m hm hbound heven
      exact hs.2 m hm (by omega) heven
    unfold a
    exact Nat.sInf_le (show a (n + 1) ∈
      {k : ℕ | ∃ t : Finset ℕ, Covers n t ∧ t.card = k} from ⟨s, hcover, hcard⟩)
