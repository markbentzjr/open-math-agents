import FormalConjectures.ErdosProblems.«441»

-- Problem: Erdős Problem 441 — lower bound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/441.lean:108 (declaration Erdos441.erdos_441.variants.lower_bound)
-- Credit: @philipsaint (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset in
theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.lower_bound := by
  refine ⟨2, fun N => ?_⟩
  set u := Nat.sqrt (N / 2)
  have h1 : u * u ≤ N / 2 := Nat.sqrt_le _
  have h2 : N / 2 < (u + 1) * (u + 1) := Nat.lt_succ_sqrt _
  have h0 : 2 * (u * u) ≤ N := by omega
  have hc : 3 * u ≤ 2 * (Icc 1 u ∪ (Ioc (u / 2) u).image (2 * ·)).card := by
    rw [card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simpa using h)]
    · simp; omega
    · simp [disjoint_left]; omega
  have hg : (Icc 1 u ∪ (Ioc (u / 2) u).image (2 * ·)).card ≤ Erdos441.g N := by
    apply le_csSup
    · exact ⟨N, by rintro k ⟨A, hA, -, rfl⟩; simpa using card_le_card hA⟩
    · refine ⟨_, fun a ha => ?_, fun a ha b hb => ?_, rfl⟩ <;> simp at ha
      · have := Nat.le_mul_self u
        rcases ha with h | ⟨j, h, rfl⟩ <;> simp <;> omega
      · simp at hb
        rcases ha with ⟨_, ha⟩ | ⟨i, ⟨_, hi⟩, rfl⟩ <;> rcases hb with ⟨_, hb⟩ | ⟨j, ⟨_, hj⟩, rfl⟩
        · exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul ha hb).trans (by omega))
        · exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul ha (by omega : 2 * j ≤ 2 * u)).trans (by linarith))
        · exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (by omega : 2 * i ≤ 2 * u) hb).trans (by linarith))
        · rw [Nat.lcm_mul_left]
          exact (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hj)).trans (by omega))
  have hN : (N : ℝ) < 2 * ((u : ℝ) + 1) ^ 2 := by
    have : N < 2 * ((u + 1) * (u + 1)) := by omega
    have : (N : ℝ) < ((2 * ((u + 1) * (u + 1)) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    nlinarith
  have hsq : √(9 / 8 * (N : ℝ)) ≤ 3 / 2 * ((u : ℝ) + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h3 : (3 : ℝ) * u ≤ 2 * (Erdos441.g N : ℝ) := by exact_mod_cast hc.trans (by omega)
  linarith
