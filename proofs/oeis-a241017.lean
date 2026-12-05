import OMAStatements.S_oeis_a241017

open OMA.S_oeis_a241017

theorem OMA.solution : type_of% @OMA.S_oeis_a241017.main := by
  have hg : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  unfold sierpinskiS proposedDelta
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow, Real.log_exp, Real.log_pow]
  ring
