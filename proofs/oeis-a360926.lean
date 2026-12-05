import OMAStatements.S_oeis_a360926

open OMA.S_oeis_a360926

private theorem reaches_from_rest (j : ℕ) :
    ∃ moves, Reaches moves (0, (j : ℤ)) (0, 0) := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨moves, path⟩ := ih
    refine ⟨moves + 1 + 1, (-1, (j : ℤ)), ⟨Or.inl (by norm_num), ?_⟩,
      (0, (j : ℤ)), ⟨Or.inr (Or.inr (by norm_num)), by simp⟩, path⟩
    push_cast
    omega

private theorem table_minimum (i j : ℕ) :
    IsLeast {moves : ℕ | Reaches moves ((i : ℤ), (j : ℤ)) (0, 0)} (T i j) := by
  have reachable (velocity altitude : ℕ) :
      ∃ moves, Reaches moves ((velocity : ℤ), (altitude : ℤ)) (0, 0) := by
    induction velocity generalizing altitude with
    | zero => simpa using reaches_from_rest altitude
    | succ velocity ih =>
      obtain ⟨moves, path⟩ := ih (altitude + velocity)
      refine ⟨moves + 1, ((velocity : ℤ), ((altitude + velocity : ℕ) : ℤ)),
        ⟨Or.inl ?_, by push_cast; rfl⟩, path⟩
      push_cast
      omega
  exact ⟨Nat.sInf_mem (reachable i j), fun _ path => Nat.sInf_le path⟩

private theorem diagonal_radicand (n : ℕ) :
    4 * (n + 1 + triangular n) = 2 * (n + 1) ^ 2 + 2 * (n + 1) := by
  have twice : 2 * triangular n = n * (n + 1) := by
    rw [triangular, mul_comm 2, Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)]
  calc
    4 * (n + 1 + triangular n) = 4 * (n + 1) + 2 * (2 * triangular n) := by ring
    _ = 2 * (n + 1) ^ 2 + 2 * (n + 1) := by rw [twice]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a360926.main := by
  rintro ⟨zerothRow, rowShift⟩ n
  cases n with
  | zero =>
    have zeroMoves : Reaches 0 (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) (0, 0) := rfl
    exact Nat.eq_zero_of_le_zero ((table_minimum 0 0).2 zeroMoves)
  | succ n =>
    have shiftedRow := rowShift (n + 1) (n + 1) (by omega)
    have zerothAtShift := zerothRow (n + 1 + triangular n) (by omega)
    rw [a, shiftedRow, show n + 1 - 1 = n by omega, zerothAtShift]
    simp only [diagonalFormula, if_neg (Nat.succ_ne_zero n)]
    rw [diagonal_radicand]
    ac_rfl
