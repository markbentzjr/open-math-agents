import OMAStatements.S_mo_229607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229607.main := by
  intro F h0 hF
  have c0 : PowerSeries.coeff 0 F = 0 := by simpa using h0
  have c1 := congrArg (PowerSeries.coeff 1) hF
  simp [pow_succ, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, c0] at c1
  norm_num at c1
  have c2 := congrArg (PowerSeries.coeff 2) hF
  simp [pow_succ, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, c0,c1] at c2
  norm_num at c2
  have c3 := congrArg (PowerSeries.coeff 3) hF
  simp [pow_succ, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, c0,c1,c2] at c3
  norm_num at c3
  have c4 := congrArg (PowerSeries.coeff 4) hF
  simp [pow_succ, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, c0,c1,c2,c3] at c4
  norm_num at c4
  have c5 := congrArg (PowerSeries.coeff 5) hF
  simp [pow_succ, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, c0,c1,c2,c3,c4] at c5
  norm_num at c5
  have c6 := congrArg (PowerSeries.coeff 6) hF
  simp [pow_succ, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, c0,c1,c2,c3,c4,c5] at c6
  norm_num at c6
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [Nat.factorial, c1]
  · norm_num [Nat.factorial, c2]
  · norm_num [Nat.factorial, c3]
  · norm_num [Nat.factorial, c4]
  · norm_num [Nat.factorial, c5]
  · norm_num [Nat.factorial, c6]
  · intro n hn1 hn2
    interval_cases n <;> norm_num [Nat.factorial, c1, c2, c3, c4, c5, c6]
