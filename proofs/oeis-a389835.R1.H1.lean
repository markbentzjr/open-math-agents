import OMAReductions.R_oeis_a389835_R1

-- Step oeis-a389835.R1.H1: hypothesis H1 of reduction oeis-a389835.R1
-- Credit: @ehsanmok

/-!
The binary weight of Nat.fib 4366 is 1611, and 1611 * e > 1611 * 2.7182818283 > 4366.
The weight is computed in the kernel through a fuel-bounded bit count `pc`, which agrees
with the sum of the base-2 digits on every number below 2 ^ fuel.
-/

namespace OMA.A389835H1

/-- Bit count with explicit fuel (structural recursion, kernel friendly). -/
def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 2 + pc f (n / 2)

theorem pc_eq : ∀ f n, n < 2 ^ f → (Nat.digits 2 n).sum = pc f n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [pc]
  | f + 1, n, h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [pc]
    · rw [Nat.digits_def' (by norm_num) hn, List.sum_cons, pc_eq f (n / 2) (by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h; exact h)]
      simp [pc, hn.ne']

theorem fib_lt : Nat.fib 4366 < 2 ^ 3100 := by decide +kernel

theorem pc_fib : pc 3100 (Nat.fib 4366) = 1611 := by decide +kernel

end OMA.A389835H1

open OMA.A389835H1 in
theorem OMA.solution : OMA.R_oeis_a389835_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  have h : OMA.S_oeis_a389835.wt (Nat.fib 4366) = 1611 := by
    unfold OMA.S_oeis_a389835.wt
    rw [pc_eq 3100 _ fib_lt, pc_fib]
  rw [h]
  have := Real.exp_one_gt_d9
  push_cast
  linarith
