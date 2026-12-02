import OMAStatements.S_mo_449289

open OMA.S_mo_449289

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  constructor
  · intro n hn1 hn7
    interval_cases n <;> decide +kernel
  constructor
  · intro n hn1 hn8
    interval_cases n <;> decide +kernel
  · intro n hn1 hf
    have hf' : (n ^ 2 + n + 4) / 2 ≤ 8 := by
      simpa [f] using hf
    have hb := (Nat.div_le_iff_le_mul (show 0 < 2 by norm_num)).mp hf'
    have hn3 : n ≤ 3 := by
      by_contra hnot
      have hn4 : 4 ≤ n := by omega
      nlinarith
    interval_cases n <;> decide +kernel
