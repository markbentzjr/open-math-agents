import OMAStatements.S_mo_282596

open OMA.S_mo_282596 Polynomial

private noncomputable def H : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => (H n).derivative - C 2 * X * H n

private theorem H_degree (n : ℕ) : H n ≠ 0 ∧ (H n).natDegree = n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    obtain ⟨hn,hd⟩ := ih
    have hc : (C (2 : ℝ) : Polynomial ℝ) ≠ 0 := by simp
    have hX : (X : Polynomial ℝ) ≠ 0 := X_ne_zero
    have hm : (C 2 * X * H n).natDegree = n+1 := by
      rw [natDegree_mul (mul_ne_zero hc hX) hn, natDegree_mul hc hX,
        natDegree_C, natDegree_X, hd]
      omega
    have hder := natDegree_derivative_le (H n)
    have hlt : (H n).derivative.natDegree < (C 2 * X * H n).natDegree := by
      omega
    have hsucc : (H (n+1)).natDegree = n+1 := by
      rw [H, natDegree_sub_eq_right_of_natDegree_lt hlt, hm]
    exact ⟨fun h => by simp [h] at hsucc, hsucc⟩

private theorem gaussian_derivative (x : ℝ) :
    HasDerivAt gaussian (-(2*x)*gaussian x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg).exp
  change HasDerivAt (fun t : ℝ => Real.exp (-(t^2))) (-(2*x)*Real.exp (-(x^2))) x
  convert h using 1 <;> try rfl
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_282596.main := by
  have formula (n : ℕ) : iteratedDeriv n gaussian = fun x => (H n).eval x * gaussian x := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have hEq : deriv (fun t => (H n).eval t * gaussian t) x =
          (H n).derivative.eval x * gaussian x + (H n).eval x * (-(2*x)*gaussian x) :=
        (((H n).hasDerivAt x).mul (gaussian_derivative x)).deriv
      rw [hEq]
      simp [H]
      ring
  intro n
  exact ⟨H n, (H_degree n).1, (H_degree n).2, congrFun (formula n)⟩