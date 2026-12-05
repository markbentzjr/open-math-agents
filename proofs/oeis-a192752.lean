import OMAStatements.S_oeis_a192752
import Mathlib

/-!
Proof. `u n` is the pair (constant term, coefficient of X) of p n reduced with X^2 = X + 1
(`A`, by induction: multiplying c + d X by X gives d + (c + d) X). Both components are given by
Fibonacci numbers (`B`, by induction with the Fibonacci recurrence).
-/

def OMA.u : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => ((u n).2 + 4*n+7, (u n).1 + (u n).2)

open Polynomial OMA OMA.S_oeis_a192752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192752.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : a n = (u n).1 := by
    have ⟨s, hs⟩ : ∃ s, p n = (X^2-X-1)*s + (C (u n).1 + C (u n).2 * X) := by
      induction n with
      | zero => exact ⟨0, by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨X*s + C (u n).2, by simp [p, u, hs]; ring⟩
    rw [a, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
      ((show degree _ ≤ 1 by compute_degree).trans_lt (by
        rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
        norm_num))]
    simp [-eq_intCast, coeff_C]
  have B (n : ℕ) : (u n).1 = Nat.fib (n+3) + 5 * Nat.fib (n+2) - 2 * Nat.fib (n+1) - 4 ∧
      (u n).2 = Nat.fib (n+4) + 5 * Nat.fib (n+3) - 2 * Nat.fib (n+2) - 4 * n - 11 := by
    induction n with
    | zero => norm_num [u, Nat.fib_add_two]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [u, h1, h2, Nat.fib_add_two]
      constructor <;> push_cast <;> ring
  intro n
  rw [A, (B n).1]
  ring
