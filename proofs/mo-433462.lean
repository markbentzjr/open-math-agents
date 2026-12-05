import OMAStatements.S_mo_433462

-- Counterexample from the comments: `u = x⁴` and `v = x²` on `[-1, 1]`.
-- Both have nonnegative second derivative, `x⁴ ≤ x²` there, they touch at `0`,
-- and they differ at `1/2`.

namespace OMA.P_mo_433462

lemma d2_pow (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => x ^ n) x = (n * (n - 1) : ℝ) * x ^ (n - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun x : ℝ => x ^ n) = fun x => (n : ℝ) * x ^ (n - 1) := by
    funext y; simp
  rw [h1]
  simp only [deriv_const_mul_field', deriv_pow_field]
  push_cast
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [Nat.sub_zero, Nat.add_sub_cancel]
    push_cast
    ring

end OMA.P_mo_433462

open OMA.P_mo_433462 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433462.main) := by
  intro h
  rcases h (fun x => x ^ 4) (fun x => x ^ 2) (by fun_prop) (by fun_prop)
      (by intro x _; rw [d2_pow]; norm_num; positivity)
      (by intro x _; rw [d2_pow]; norm_num)
      (by
        intro x hx
        obtain ⟨h1, h2⟩ := hx
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg x, pow_two_nonneg (x ^ 2)]) with h | h
  · have := h 0 ⟨by norm_num, by norm_num⟩
    norm_num at this
  · have := h (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at this
