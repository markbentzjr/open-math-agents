import OMAStatements.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  rcases q with ⟨x, y⟩
  constructor
  · intro h
    have hz : x ^ 2 - 1 = 0 ∧ y ^ 2 - 1 = 0 := by
      have hmul : (x ^ 2 - 1) * (x ^ 2 - 1) + (y ^ 2 - 1) * (y ^ 2 - 1) = 0 := by
        simpa [pow_two] using h
      exact mul_self_add_mul_self_eq_zero.mp hmul
    have hx2 : x ^ 2 = 1 := sub_eq_zero.mp hz.1
    have hy2 : y ^ 2 = 1 := sub_eq_zero.mp hz.2
    have hx : x = 1 ∨ x = -1 := sq_eq_one_iff.mp hx2
    have hy : y = 1 ∨ y = -1 := sq_eq_one_iff.mp hy2
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
  · intro h
    simp at h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> norm_num [hx, hy]
