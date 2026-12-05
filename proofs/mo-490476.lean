import OMAStatements.S_mo_490476

-- Original counterexample and corrected duality by @cclyles.
-- Functions into Unit form a subsingleton, so their precomposition map is injective.
theorem OMA.solution : type_of% @OMA.S_mo_490476.main := by
  constructor
  · intro h
    obtain ⟨e, _⟩ := (h Empty Unit Unit Empty.elim).1.mp
      (fun _ _ _ => Subsingleton.elim _ _) ()
    exact e.elim
  · intro X Y Z _ f
    exact ⟨Function.injective_comp_right_iff_surjective,
      Function.surjective_comp_right_iff_injective⟩
