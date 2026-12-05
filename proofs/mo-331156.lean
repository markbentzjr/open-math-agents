import OMAStatements.S_mo_331156


private def h (t : ℂ) : ℂ := t * (t - 1)

private def f : (Fin 2 → ℂ) ≃ (Fin 2 → ℂ) where
  toFun z := ![z 1, z 0 + h (z 1)]
  invFun z := ![z 1 - h (z 0), z 0]
  left_inv z := by
    funext i
    fin_cases i <;> simp
  right_inv z := by
    funext i
    fin_cases i <;> simp

private lemma diff_f : Differentiable ℂ f := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_apply 1
  · exact (differentiable_apply 0).add
      ((differentiable_apply 1).mul ((differentiable_apply 1).sub_const 1))

private lemma diff_f_inv : Differentiable ℂ f.symm := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact (differentiable_apply 1).sub
      ((differentiable_apply 0).mul ((differentiable_apply 0).sub_const 1))
  · exact differentiable_apply 0

private def p : Fin 2 → ℂ := ![0, 1]
private def q : Fin 2 → ℂ := ![1, 0]

private lemma fp : f p = q := by
  funext i
  fin_cases i <;> norm_num [f, p, q, h]

private lemma fq : f q = p := by
  funext i
  fin_cases i <;> norm_num [f, p, q, h]

private lemma p_ne_q : p ≠ q := by
  intro heq
  have h0 := congrFun heq (0 : Fin 2)
  norm_num [p, q] at h0

private lemma two_cycle (z : Fin 2 → ℂ) (hz : f (f z) = z) (hn : f z ≠ z) :
    z = p ∨ z = q := by
  have h0 : z 0 + h (z 1) = z 0 := congrFun hz 0
  have hy : h (z 1) = 0 := by linear_combination h0
  have h1 : z 1 + h (z 0 + h (z 1)) = z 1 := congrFun hz 1
  rw [hy, add_zero] at h1
  have hx : h (z 0) = 0 := by linear_combination h1
  simp only [h, mul_eq_zero, sub_eq_zero] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hn (by
      funext i
      fin_cases i <;> norm_num [f, h, hx, hy])).elim
  · left
    funext i
    fin_cases i <;> simp [p, hx, hy]
  · right
    funext i
    fin_cases i <;> simp [q, hx, hy]
  · exact (hn (by
      funext i
      fin_cases i <;> norm_num [f, h, hx, hy])).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331156.main) := by
  intro hall
  obtain ⟨g, _, _, hg⟩ := hall 2 f diff_f diff_f_inv
  have hs (z : Fin 2 → ℂ) : g (g z) = f z := congrFun hg z
  have hc (z : Fin 2 → ℂ) : f (g z) = g (f z) := by
    rw [← hs (g z), ← hs z]
  have hperiod : f (f (g p)) = g p := by rw [hc, hc, fp, fq]
  have hnonfix : f (g p) ≠ g p := by
    rw [hc, fp]
    exact fun heq => p_ne_q (g.injective heq).symm
  rcases two_cycle (g p) hperiod hnonfix with hp | hq
  · have hgp := hs p
    rw [hp, hp, fp] at hgp
    exact p_ne_q hgp
  · have hgq : g q = p := by
      rw [← fp, ← hc, hq, fq]
    have hgp := hs p
    rw [hq, hgq, fp] at hgp
    exact p_ne_q hgp

