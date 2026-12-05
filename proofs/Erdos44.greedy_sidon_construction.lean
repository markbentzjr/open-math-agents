import FormalConjectures.ErdosProblems.«44»
open Finset

-- Problem: Erdős Problem 44: Extending Sidon Sets — greedy sidon construction
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/44.lean:138 (declaration Erdos44.greedy_sidon_construction)
-- Credit: @Rahul-007afk (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @Erdos44.greedy_sidon_construction := by
  intro N hN
  classical
  obtain ⟨A, hA, hmax⟩ := exists_max_image ((Icc 1 N).powerset.filter fun A : Finset ℕ => IsSidon (A : Set ℕ)) card ⟨∅, by simp [IsSidon]⟩
  rw [mem_filter, mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  have hcover : Icc 1 N ⊆ (A ×ˢ A ×ˢ A).image
      fun t : ℕ × ℕ × ℕ => if t.1 = t.2.1 then (t.2.1 + t.2.2) / 2 else t.2.1 + t.2.2 - t.1 := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact mem_image.2 ⟨(x, x, x), by simp [hxA], by simp; omega⟩
    · have hins : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ) := fun hs => by
        have := hmax _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hA.1), hs⟩)
        rw [card_insert_of_notMem hxA] at this
        omega
      rw [coe_insert, Set.insert_eq, Set.union_comm, Set.IsSidon.insert hA.2] at hins
      push Not at hins
      obtain ⟨-, a, ha, b, hb, h⟩ := hins
      by_cases e : x + x = a + b
      · exact mem_image.2 ⟨(a, a, b), by simp_all, by simp; omega⟩
      · obtain ⟨c, hc, h⟩ := h e
        by_cases hab : a = b
        · exact (hxA (by obtain rfl : x = c := (by omega); exact hc)).elim
        · exact mem_image.2 ⟨(a, b, c), by simp_all, by simp [hab]; omega⟩
  have := (card_le_card hcover).trans card_image_le
  simpa [card_product, pow_three] using this
