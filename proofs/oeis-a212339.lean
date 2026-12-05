import OMAStatements.S_oeis_a212339

open OMA.S_oeis_a212339 PowerSeries

private noncomputable def D : PowerSeries ℚ := 1 - X^1 - X^2 - C (2 : ℚ)*X^3

private theorem short_eq (f : ℕ → ℚ) : D * mk (shortBranches f) = mk f := by
  refine PowerSeries.ext fun n => ?_
  unfold D
  simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_mk]
  simp only [coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  cases n with
  | zero => simp [shortBranches]
  | succ n =>
    cases n with
    | zero => simp [shortBranches]
    | succ n =>
      cases n with
      | zero => simp [shortBranches]; ring
      | succ k =>
        have h1 : 1 ≤ k+1+1+1 := by omega
        have h2 : 2 ≤ k+1+1+1 := by omega
        have h3 : 3 ≤ k+1+1+1 := by omega
        simp only [if_pos h1, if_pos h2, if_pos h3]
        change shortBranches f (k+3) - shortBranches f (k+2) -
          shortBranches f (k+1) - 2*shortBranches f k = f (k+3)
        rw [shortBranches]
        ring

theorem OMA.solution : type_of% @OMA.S_oeis_a212339.main := by
  have Hz : D * zeroMarks = 1 := by
    unfold zeroMarks
    rw [short_eq]
    refine PowerSeries.ext fun n => ?_
    simp [coeff_one]
  have Ha : D * mk a = markedRoot := by
    unfold a
    rw [short_eq]
    exact PowerSeries.ext fun _ => coeff_mk _ _
  have HD : D = (1 - 2*X)*(1+X+X^2) := by unfold D; rw [map_ofNat C 2]; ring
  change ((1 - 2*X)^3 * (1+X+X^2)^3) * mk a = X^4 * (5+4*X+4*X^2)
  rw [← mul_pow, ← HD]
  calc
    D^3 * mk a = D^2 * (D*mk a) := by ring
    _ = D^2 * markedRoot := by rw [Ha]
    _ = X * ((D*zeroMarks - D*shortLeft) * (D*zeroMarks)) := by unfold markedRoot; ring
    _ = X^4 * (5+4*X+4*X^2) := by rw [Hz]; unfold D shortLeft; rw [map_ofNat C 2]; ring