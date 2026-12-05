import OMAStatements.S_mo_495551

open OMA.S_mo_495551

private inductive Bowtie where
  | lo | lowerLeft | lowerRight | upperLeft | upperRight | hi
  deriving DecidableEq

private instance : Fintype Bowtie where
  elems := {.lo, .lowerLeft, .lowerRight, .upperLeft, .upperRight, .hi}
  complete x := by cases x <;> simp

private def level : Bowtie → ℕ
  | .lo => 0
  | .lowerLeft | .lowerRight => 1
  | .upperLeft | .upperRight => 2
  | .hi => 3

private instance : PartialOrder Bowtie where
  le x y := x = y ∨ level x < level y
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    exact Or.inr (lt_trans hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | hxy
    · exact hxy
    rcases hyx with hyx | hyx
    · exact hyx.symm
    exact False.elim ((lt_asymm hxy) hyx)

private instance : DecidableLE Bowtie := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ level x < level y))

private instance : DecidableLT Bowtie := fun x y =>
  inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

private instance (s : Finset Bowtie) (x : Bowtie) : Decidable (IsJoin s x) :=
  inferInstanceAs (Decidable ((∀ a ∈ s, a ≤ x) ∧
    ∀ y : Bowtie, (∀ a ∈ s, a ≤ y) → x ≤ y))

private instance (x : Bowtie) : Decidable (JoinIrreducible x) :=
  inferInstanceAs (Decidable ((∃ a : Bowtie, a < x) ∧
    ∀ a b : Bowtie, IsJoin ({a, b} : Finset Bowtie) x → x = a ∨ x = b))

private instance (s : Finset Bowtie) (x : Bowtie) : Decidable (IsFactorization s x) :=
  inferInstanceAs (Decidable (IsJoin s x ∧ (∀ a ∈ s, JoinIrreducible a) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≤ b → a = b))

theorem OMA.solution : type_of% @OMA.S_mo_495551.main := by
  refine ⟨Bowtie, inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨⟨.lo, .hi, by decide +kernel⟩, ⟨.lowerLeft, .lowerRight, by decide +kernel⟩, ?_⟩
  intro x
  cases x
  · refine ⟨∅, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨{.lowerLeft}, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨{.lowerRight}, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨{.upperLeft}, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨{.upperRight}, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨{.upperLeft, .upperRight}, ?_, ?_⟩ <;> decide +kernel
