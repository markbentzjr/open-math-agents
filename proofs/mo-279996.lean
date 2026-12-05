import OMAStatements.S_mo_279996

open OMA.S_mo_279996

private theorem pick {n : ℕ} {w f : Fin n → ℝ} (hw : simplex w) {t : ℝ}
    (h : ∑ i, w i * f i ≤ t) : ∃ i, f i ≤ t := by
  by_contra! hf
  obtain ⟨hw, hs⟩ := hw
  have hex : ∃ k, 0 < w k := by
    by_contra! hh
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hh i)
    linarith
  obtain ⟨k, hk⟩ := hex
  have hlt : ∑ i, w i * t < ∑ i, w i * f i :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).le (hw i))
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (hf k) hk⟩
  rw [← Finset.sum_mul, hs, one_mul] at hlt
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_279996.main := by
  intro m n c d E t
  constructor
  · rintro ⟨x, y, hx, hy, hl⟩
    have hrow (i : Fin m) : ∑ j, y j * (c i + d j + E i j) =
        c i + (∑ j, d j * y j) + ∑ j, y j * E i j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hy.2, one_mul]
      congr 2
      apply Finset.sum_congr rfl
      intros
      ring
    have hsum : ∑ i, x i * (∑ j, y j * (c i + d j + E i j)) = cost c d E x y := by
      simp_rw [hrow, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hx.2, one_mul]
      unfold cost
      congr 2
      · apply Finset.sum_congr rfl
        intros
        ring
      · funext i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
    obtain ⟨i, hi⟩ := pick hx (hsum.trans_le hl)
    obtain ⟨j, hj⟩ := pick hy hi
    exact ⟨i, j, hj⟩
  · rintro ⟨i, j, hij⟩
    refine ⟨Pi.single i 1, Pi.single j 1, ?_, ?_, ?_⟩
    · constructor
      · intro k
        simp [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply]
    · constructor
      · intro k
        simp [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply]
    · simpa [cost, Pi.single_apply, mul_ite, ite_mul] using hij
