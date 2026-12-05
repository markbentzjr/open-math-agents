import FormalConjectures.ErdosProblems.«302»

open Filter Finset

theorem OMA.solution : type_of% @Erdos302.erdos_302.variants.lower_five_eighths := by
  intro f hf ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1] with N h
  have hA : ∀ a ∈ (range ((N / 4 + 1) / 2)).image (2 * · + 1) ∪ Ioc (N / 2) N, a % 2 = 1 ∧ 4 * a ≤ N ∨ N < 2 * a ∧ a ≤ N := by
    simp; rintro a (⟨i, hi, rfl⟩ | h) <;> omega
  have := (hf N).2 ⟨_, fun a ha => mem_Icc.2 (by have := hA a ha; omega), fun a ha b hb c hc _ _ _ h => ?_, rfl⟩
  · rw [card_union_of_disjoint (by simp [disjoint_left]; omega), card_image_of_injective _ (fun _ _ h => by omega), card_range, Nat.card_Ioc] at this
    have : 5 * N ≤ 8 * f N + 8 := by omega
    rify at this
    linarith
  have := hA a ha; have := hA b hb; have := hA c hc
  obtain ⟨_, _, _⟩ : 0 < a ∧ 0 < b ∧ 0 < c := by omega
  field_simp at h
  norm_cast at h
  have := h ▸ @Nat.even_mul b c
  simp_rw [Nat.even_mul, Nat.even_add, Nat.even_iff] at this
  rcases (by omega : N < 2 * a ∧ b ≤ N ∧ c ≤ N ∨ 4 * a ≤ N ∧ N < 2 * b ∧ N < 2 * c) with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith
