import OMAStatements.S_mo_222255
import Mathlib

/-!
Disproof for MathOverflow 222255: `f = id` is monotone and non-constant, and the sequences
`(0, 2)` and `(1, 1)` give the same `c(λ) = 2 - 2λ`, but they are not permutations of each other.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222255.main) := by
  intro h
  obtain ⟨σ, hσ⟩ := h 2 id monotone_id ⟨0, 1, by norm_num⟩ ![0, 2] ![1, 1] (by
    funext t
    simp [OMA.S_mo_222255.c, Fin.sum_univ_two]
    ring)
  have h0 := congrFun hσ 0
  simp only [Function.comp_apply, Matrix.cons_val_zero] at h0
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h1 | h1 <;> rw [h1] at h0 <;> norm_num at h0
