import FormalConjectures.OpenQuantumProblems.«23»

/-! Use the established overlap constant and normalization for the Hesse family.
The first proof is credited to @jlgmaarav. Later revisions: @MMexicann and @jacklarmer. -/

open OpenQuantumProblem23

theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_three := by
  have h3 : √3 ^ 2 = 3 := by simp
  have hs : hesseS ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have fourth (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := pow_mul x 2 2
  have hω : ω = ⟨-1 / 2, √3 / 2⟩ := by apply Complex.ext <;> simp [ω]
  have hω2 : (⟨-1 / 2, √3 / 2⟩ : ℂ) ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
    apply Complex.ext <;> simp [pow_two] <;> nlinarith [h3]
  refine ⟨hesseFamily, hesseFamily_normalized, fun i j hij => ?_⟩
  rw [sicOverlapSq_three]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [overlapSq, hesseFamily, vec3, Fin.sum_univ_three, hω, hω2, Complex.normSq_apply] <;>
    ring_nf <;> norm_num [fourth, h3, hs]
