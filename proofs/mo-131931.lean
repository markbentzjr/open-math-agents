import OMAStatements.S_mo_131931

open OMA.S_mo_131931 in
theorem OMA.solution : type_of% @OMA.S_mo_131931.main := by
  have hlo : (64899922958 / 100000000 : ℝ) < Real.sqrt (540 ^ 2 + 360 ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hhi : Real.sqrt (540 ^ 2 + 360 ^ 2) < (64899922959 / 100000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  norm_num at hlo hhi
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · rw [abs_lt]; constructor <;> norm_num at hlo hhi ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at hlo hhi ⊢ <;> linarith
