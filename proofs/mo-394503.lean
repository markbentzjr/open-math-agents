import OMAStatements.S_mo_394503
import Mathlib

/-!
Take `p = x^2 + y^2` (the example given by Jonny Evans in a comment on the question). Its real
zeros are exactly the points with `x = y = 0`, and its partial derivatives `2x`, `2y`, `0` all
vanish there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394503.main := by
  refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h
    simp at this
  · ext x
    simp only [Set.mem_ofPred_eq, map_add, map_pow, MvPolynomial.eval_X]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · rintro ⟨h0, h1⟩
      rw [h0, h1]; ring
  · intro x hx i
    simp only [map_add, map_pow, MvPolynomial.eval_X] at hx
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X, h0, h1]
