import OMAStatements.S_mo_388671

open OMA.S_mo_388671

theorem OMA.solution : type_of% @OMA.S_mo_388671.main := by
  classical
  intro S _ f
  constructor
  · intro g hg
    let emb : S ↪ Assignment f :=
      { toFun := fun x => ⟨(x, g x), by
          intro hx
          change g x = x at hx
          simpa [hx] using (hg x).symm⟩
        inj' := fun x y h => congrArg (fun p : Assignment f => p.val.1) h }
    refine ⟨Finset.univ.map emb, ⟨?_, by simp⟩, ?_⟩
    · intro p hp q hq hn
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hq
      change x ≠ y ∧ (g x = y → g y = f x) ∧ (g y = x → g x = f y)
      exact ⟨fun he => hn (congrArg emb he), fun h => h ▸ hg x, fun h => h ▸ hg y⟩
    · intro p
      constructor
      · intro hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hp
        rfl
      · intro hp
        exact Finset.mem_map.mpr ⟨p.val.1, Finset.mem_univ _,
          Subtype.ext (Prod.ext rfl hp)⟩
  · intro c hc
    let source (p : Assignment f) := p.val.1
    have hinj : Set.InjOn source c := by
      intro p hp q hq h
      by_contra hn
      exact (hc.isClique hp hq hn).1 h
    have hcard : (c.image source).card = Fintype.card S :=
      (Finset.card_image_of_injOn hinj).trans hc.card_eq
    have himage : c.image source = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard.ge)
    have hcover (x : S) : ∃ pair, pair ∈ c ∧ source pair = x :=
      Finset.mem_image.mp (by rw [himage]; exact Finset.mem_univ _)
    choose pair hmem hsrc using hcover
    let g (x : S) := (pair x).val.2
    have hg (x : S) : g (g x) = f x := by
      by_cases he : g x = x
      · have he' : (pair x).val.2 = (pair x).val.1 := he.trans (hsrc x).symm
        have hf := (pair x).property he'
        rw [show (pair x).val.1 = x from hsrc x] at hf
        exact (congrArg g he).trans (he.trans hf.symm)
      · have hne : pair x ≠ pair (g x) := by
          intro h
          exact he ((hsrc (g x)).symm.trans ((congrArg source h).symm.trans (hsrc x)))
        have hadj := hc.isClique (hmem x) (hmem (g x)) hne
        have h := hadj.2.1 (hsrc (g x)).symm
        rwa [show (pair x).val.1 = x from hsrc x] at h
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · intro p
      constructor
      · intro hp
        exact congrArg (fun q : Assignment f => q.val.2) (hinj (hmem p.val.1) hp (hsrc p.val.1))
      · intro h
        have hp : pair p.val.1 = p := Subtype.ext (Prod.ext (hsrc p.val.1) h)
        exact hp ▸ hmem p.val.1
    · intro g' hg'
      funext x
      have hx := (hg'.2 (pair x)).mp (hmem x)
      rwa [show (pair x).val.1 = x from hsrc x] at hx
