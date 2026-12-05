import OMAStatements.S_arxiv_2110_03812

open OMA.S_arxiv_2110_03812

private lemma spec2 (G : Digraph 2) (h00 : G 0 0 = false) (h10 : G 1 0 = false) (h11 : G 1 1 = false) :
    OMA.S_arxiv_2110_03812.spectrum G = {0} := by
  ext lam; simp only [OMA.S_arxiv_2110_03812.spectrum, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hnn, hrs, ho⟩ => ?_, fun h => ?_⟩
  · have r0 := hrs 0; have r1 := hrs 1
    simp only [Fin.sum_univ_two, rowSlack, h00, h10, h11, Bool.false_eq_true, ite_false, zero_add, add_zero] at r0 r1 ho
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> assumption)
      simp only [hx1, ite_self, zero_sub, zero_mul, add_zero] at ho
      nlinarith [sq_pos_of_ne_zero hx0]
    · nlinarith [mul_nonneg (hnn 0) r0, mul_nonneg (hnn 1) r1, sq_pos_of_ne_zero hx1]
  · subst h
    refine ⟨![1, 0], fun h => by simpa using congrFun h 0, fun i => by fin_cases i <;> norm_num,
      fun i => by fin_cases i <;> simp [rowSlack, Fin.sum_univ_two, h00, h10, h11],
      by simp [rowSlack, Fin.sum_univ_two, h00]⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_03812.main := by
  let D : Digraph 2 := fun _ _ => false
  let E : Digraph 2 := fun i j => decide (i = 0 ∧ j = 1)
  refine ⟨2, D, E, by decide, by decide, by decide, ?_⟩
  rw [spec2 D rfl rfl rfl, spec2 E rfl rfl rfl]
