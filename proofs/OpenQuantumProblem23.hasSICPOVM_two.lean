import FormalConjectures.OpenQuantumProblems.«23»

/-!
# Shorter proof of `OpenQuantumProblem23.hasSICPOVM_two`
-/

open OpenQuantumProblem23 Real Complex

theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_two := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by positivity)
  have ha : tetraA ^ 2 = 1 / 3 := sq_sqrt (by positivity)
  have hb : tetraB ^ 2 = 2 / 3 := sq_sqrt (by positivity)
  have h4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 ∧ x ^ 6 = (x ^ 2) ^ 3 := fun x => ⟨by ring, by ring⟩
  have hω : ω = ⟨-1 / 2, √3 / 2⟩ := ext (by simp [ω]) (by simp [ω])
  refine ⟨qubitSICFamily, qubitSICFamily_normalized, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [sicOverlapSq, overlapSq, qubitSICFamily, vec2, Fin.sum_univ_two, hω, pow_two,
      normSq_apply] <;>
    ring_nf <;> simp only [h4, ha, hb, h3] <;> norm_num
