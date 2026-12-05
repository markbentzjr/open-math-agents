import OMAStatements.S_oeis_a355259
import Mathlib

-- Problem: A355259, the interpolating polynomials of the columns of A355257 generate those columns.
-- Upstream: formal-conjectures statements/oeis-a355259.lean:0 (declaration OMA.S_oeis_a355259.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Column `k + 1` of the array is a polynomial in `n` of degree at most `k`: with `i = k + 1 - j`,
`C(n + i - 1, i) = n^(i rising) / i!`, so `A(n, k+1) = P_k(n)` for the explicit polynomial
`P_k = Sum_j c_j / i! * ascPochhammer i`. A polynomial of degree `< k + 1` equals its Lagrange
interpolant on the `k + 1` nodes `0, ..., k`, which gives the claim. -/

namespace OMA.A355259Aux

open OMA.S_oeis_a355259 Polynomial

noncomputable def P (k : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 (k + 1),
    C ((((k + 1).factorial / j * (2 ^ j - 1) : ℕ) : ℚ) / ((k + 1 - j).factorial : ℚ)) *
      ascPochhammer ℚ (k + 1 - j)

theorem evalP (k n : ℕ) : (P k).eval (n : ℚ) = (A n (k + 1) : ℚ) := by
  unfold P A
  rw [Polynomial.eval_finset_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [Polynomial.eval_mul, Polynomial.eval_C, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose']
  have e : n + (k + 1) - j - 1 = n + (k + 1 - j) - 1 := by omega
  rw [e]
  have hf : ((k + 1 - j).factorial : ℚ) ≠ 0 := by positivity
  simp only [Nat.cast_mul]
  field_simp

theorem degP (k : ℕ) : (P k).degree < ((Finset.range (k + 1)).card : WithBot ℕ) := by
  rw [Finset.card_range]
  have h : (P k).natDegree ≤ k := by
    unfold P
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_Icc] at hj
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [ascPochhammer_natDegree]
    omega
  calc (P k).degree ≤ (P k).natDegree := Polynomial.degree_le_natDegree
    _ < ((k + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_of_le h

theorem solve :
    ∀ k : ℕ, ∀ n : ℕ,
      (Lagrange.interpolate (Finset.range (k + 1)) (Nat.cast (R := ℚ))
        (fun m => (A m (k + 1) : ℚ))).eval (n : ℚ) = (A n (k + 1) : ℚ) := by
  intro k n
  have hinj : Set.InjOn (Nat.cast (R := ℚ)) (Finset.range (k + 1) : Set ℕ) :=
    Nat.cast_injective.injOn
  rw [← Lagrange.eq_interpolate_of_eval_eq (r := fun m => (A m (k + 1) : ℚ)) (f := P k) hinj
    (degP k) (fun i _ => evalP k i)]
  exact evalP k n

end OMA.A355259Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a355259.main := OMA.A355259Aux.solve
