import OMAReductions.R_OeisA217703_conjecture_1_R2

-- Step H1 of reduction OeisA217703.conjecture_1.R2 (reductions/OeisA217703.conjecture_1.R2.lean)
-- Credit: @julianibarz

/-! Evaluation at one and positivity for the polynomials of OEIS A217703. -/

open Polynomial OeisA217703

private theorem eval_sub_step (n : ℕ) (x : ℤ) :
    (polyS (n + 2)).eval x - ((n + 2 : ℕ) : ℤ) ^ 2 * (polyS (n + 1)).eval x =
      (x - 1) * (polyS (n + 1)).eval x +
        ((n + 1 : ℕ) : ℤ) ^ 2 *
          ((polyS (n + 1)).eval x - ((n + 1 : ℕ) : ℤ) ^ 2 * (polyS n).eval x) := by
  rw [polyS]
  simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  ring

private theorem eval_one_step (n : ℕ) :
    (polyS (n + 1)).eval 1 = ((n + 1 : ℕ) : ℤ) ^ 2 * (polyS n).eval 1 := by
  induction n with
  | zero => norm_num [polyS]
  | succ n ih =>
      apply sub_eq_zero.mp
      rw [eval_sub_step n 1]
      simp [ih]

private theorem eval_one_factorial (n : ℕ) :
    (polyS n).eval 1 = (n.factorial : ℤ) ^ 2 := by
  induction n with
  | zero => norm_num [polyS]
  | succ n ih =>
      rw [eval_one_step n, ih, Nat.factorial_succ, Nat.cast_mul, mul_pow]

private theorem eval_pos_and_step (x : ℤ) (hx : 1 ≤ x) (n : ℕ) :
    0 < (polyS n).eval x ∧
      ((n + 1 : ℕ) : ℤ) ^ 2 * (polyS n).eval x ≤ (polyS (n + 1)).eval x := by
  induction n with
  | zero => simpa [polyS] using And.intro Int.zero_lt_one hx
  | succ n ih =>
      obtain ⟨hpos, hstep⟩ := ih
      have hn : 0 < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
      have hnext : 0 < (polyS (n + 1)).eval x :=
        (mul_pos (pow_pos hn 2) hpos).trans_le hstep
      refine ⟨hnext, sub_nonneg.mp ?_⟩
      rw [eval_sub_step n x]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx) hnext.le)
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hstep))

theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R2.H1 := by
  exact ⟨eval_one_factorial, fun n x hx => (eval_pos_and_step x hx n).1⟩
