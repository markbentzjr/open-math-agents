import OMAStatements.S_mo_220685

open OMA.S_mo_220685

theorem OMA.solution : type_of% @OMA.S_mo_220685.main := by
  classical
  intro n x y hx hxsum hy hysum
  let S := insert (1 : ℝ) (Finset.univ.image (fun i => x i / y i))
  have hs : S.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let m := S.min' hs
  have hm : 0 < m := by
    have hmS := S.min'_mem hs
    rcases Finset.mem_insert.mp hmS with h | h
    · change 0 < S.min' hs
      rw [h]; norm_num
    · obtain ⟨i, _, h⟩ := Finset.mem_image.mp h
      change 0 < S.min' hs
      rw [← h]
      exact div_pos (hx i) (hy i)
  have hm1 : m ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self ..)
  let t := m / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : 0 < 1 - t := by dsimp [t]; linarith
  let w (i : Fin n) := x i - t * y i
  have hw (i : Fin n) : 0 < w i := by
    have h : m ≤ x i / y i := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have h' : t < x i / y i := by dsimp [t]; linarith
    exact sub_pos.mpr ((lt_div_iff₀ (hy i)).mp h')
  have hws : ∑ i, w i = 1 - t := by
    simp [w, Finset.sum_sub_distrib, ← Finset.mul_sum, hxsum, hysum]
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => (if i=j then 1-t else 0) + t*y j
  have hB (i j : Fin n) : 0 < B i j := by
    dsimp [B]
    split_ifs <;> linarith [mul_pos ht (hy j)]
  have rows (i : Fin n) : ∑ j, B i j = 1 := by
    simp [B, Finset.sum_add_distrib, ← Finset.mul_sum, hysum]
  have mix (z : Fin n → ℝ) (j : Fin n) : ∑ i, z i * B i j =
      z j * (1-t) + (∑ i, z i) * (t*y j) := by
    simp [B, mul_add, Finset.sum_add_distrib, mul_ite, ← Finset.sum_mul]
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (w i / x i) * B i j
  have hn (i j : Fin n) : normalizeRows A i j = B i j := by
    simp [normalizeRows, A, ← Finset.mul_sum, rows, (hw i).ne', (hx i).ne']
  refine ⟨A, 1-t, fun i j => mul_pos (div_pos (hw i) (hx i)) (hB i j), ht1, ?_, ?_⟩
  · intro j
    calc
      _ = ∑ i, w i * B i j := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [A]
        field_simp [(hx i).ne']
      _ = _ := by rw [mix, hws]; dsimp [w]; ring
  · intro j
    simp_rw [hn]
    rw [mix, hysum]
    ring
