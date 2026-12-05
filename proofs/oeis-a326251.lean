import OMAStatements.S_oeis_a326251

namespace A326251

open OMA.S_oeis_a326251

private def witness {n : ℕ} (hn : 4 ≤ n) : Digraph n :=
  {((⟨0, by omega⟩ : Fin n), (⟨3, by omega⟩ : Fin n)),
   ((⟨1, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n))}

private lemma witness_noncrossing {n : ℕ} (hn : 4 ≤ n) : Noncrossing (witness hn) := by
  intro e he f hf
  simp only [witness, Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp [Crosses, Fin.lt_def]

private lemma witness_nested {n : ℕ} (hn : 4 ≤ n) : ¬ Nonnesting (witness hn) := by
  intro h
  have he : ((⟨0, by omega⟩ : Fin n), (⟨3, by omega⟩ : Fin n)) ∈ witness hn := by simp [witness]
  have hf : ((⟨1, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n)) ∈ witness hn := by simp [witness]
  exact h _ he _ hf (by simp [Nests, Fin.lt_def])

/-- Adding the nesting restriction strictly reduces the count for every `n ≥ 4`. -/
theorem strict {n : ℕ} (hn : 4 ≤ n) :
    (noncrossingNonnestingGraphs n).card < (noncrossingGraphs n).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩
  · intro h
    have hl : witness hn ∈ noncrossingGraphs n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, witness_noncrossing hn⟩
    have hr : witness hn ∈ noncrossingNonnestingGraphs n := h.symm ▸ hl
    exact witness_nested hn (Finset.mem_filter.mp hr).2.2

end A326251

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326251.main) := by
  intro h
  exact (Nat.ne_of_lt (A326251.strict (n := 4) (by decide))) (h 4).symm
