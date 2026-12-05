import OMAStatements.S_oeis_a260039

-- Problem: A260039, Mathar's conjecture T(n,0) = n*A168452(n-1).
-- Upstream: formal-conjectures statements/oeis-a260039.lean:0 (declaration OMA.S_oeis_a260039.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For `k = 0`, Mullin's number is `b(0,u) = (2u)! (2u+2)! / (u! (u+2)! (u+1)! (u+1)!)`, which is
`C(u) * C(u+1)` since `C(u) = (2u)! / (u! (u+1)!)`. Hence `T(n,0) = n * Sum_u c(u) c(n-1-u)`,
which is `n * A168452(n-1)`. -/

namespace A260039Aux

open OMA.S_oeis_a260039

theorem cat_q (u : ℕ) :
    (catalan u : ℚ) = ((2 * u).factorial : ℚ) / ((u.factorial : ℚ) * ((u + 1).factorial : ℚ)) := by
  have h1 := succ_mul_catalan_eq_centralBinom u
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show u ≤ 2 * u by omega)
  rw [show 2 * u - u = u by omega] at h2
  have h3 : (u + 1) * catalan u * u.factorial * u.factorial = (2 * u).factorial := by
    rw [h1]; exact h2
  have h4 : ((u : ℚ) + 1) * (catalan u : ℚ) * (u.factorial : ℚ) * (u.factorial : ℚ) =
      ((2 * u).factorial : ℚ) := by exact_mod_cast h3
  have hf : (u.factorial : ℚ) ≠ 0 := by positivity
  have hf1 : ((u + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hf hf1), Nat.factorial_succ]
  push_cast
  linear_combination h4

theorem hb (u : ℕ) : b 0 u = (c u : ℚ) := by
  simp only [b, c]
  push_cast
  rw [cat_q, cat_q, show 2 * (u + 1) = 2 * u + 2 by ring]
  simp only [add_zero, zero_add, Nat.cast_one, one_mul, show u + 1 + 1 = u + 2 by ring]
  have h1 : (u.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((u + 1).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((u + 2).factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem solve : ∀ n : ℕ, 1 ≤ n → T n 0 = (n : ℚ) * (A168452 (n - 1) : ℚ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [T, A168452, Nat.sub_zero, Nat.add_sub_cancel]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [hb, hb]

end A260039Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a260039.main := A260039Aux.solve
