import OMAStatements.S_mo_277309

open OMA.S_mo_277309

theorem OMA.solution : type_of% @OMA.S_mo_277309.main := by
  let G : SmallGroupoid Bool := {
    Mor := Bool
    src := fun x => x
    tgt := fun x => x
    id := fun x => x
    comp := fun g _ _ => g
    inv := fun x => x
    src_id := fun _ => rfl
    tgt_id := fun _ => rfl
    src_comp := fun _ _ _ => rfl
    tgt_comp := fun _ _ e => e
    comp_id_left := fun _ => rfl
    comp_id_right := fun _ => rfl
    src_inv := fun _ => rfl
    tgt_inv := fun _ => rfl
    comp_inv_left := fun _ => rfl
    comp_inv_right := fun _ => rfl
  }
  let A : AnchoredBundle Bool := {
    Fiber := fun _ => PUnit
    Tangent := fun _ => PUnit
    anchor := fun _ x => x
  }
  have htriv : ∀ x : Bool, Subsingleton (A.Tangent x) := by
    intro x
    constructor
    intro a b
    cases a
    cases b
    rfl
  have hfib : ∀ x : Bool, Subsingleton (A.Fiber x) := by
    intro x
    constructor
    intro a b
    cases a
    cases b
    rfl
  have hsrc : ∀ x : Bool, Subsingleton {g : G.Mor // G.src g = x} := by
    intro x
    constructor
    intro a b
    apply Subtype.ext
    change a.1 = b.1
    exact a.2.trans b.2.symm
  have hsurj : IsTransitiveAlgebroid A := by
    intro x y
    exact ⟨y, rfl⟩
  have hnot : ¬ IsTransitiveGroupoid G := by
    intro ht
    obtain ⟨g, hs, htgt⟩ := ht false true
    have hft : false = true := hs.symm.trans htgt
    cases hft
  exact ⟨Bool, G, A, hsurj, ⟨htriv, hsrc, hfib⟩, hnot⟩
