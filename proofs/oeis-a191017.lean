import OMAStatements.S_oeis_a191017
theorem OMA.solution : type_of% @OMA.S_oeis_a191017.main := fun p _ => by
  rw [OMA.S_oeis_a191017.kron14, show ((p : ℤ) : ZMod 8) = ((p % 56 : ℕ) : ℤ) by rw [ZMod.intCast_eq_intCast_iff']; omega, jacobiSym.mod_left, show (p : ℤ) % (7 : ℕ) = ((p % 56 : ℕ) : ℤ) % (7 : ℕ) by omega, ← jacobiSym.mod_left]
  have := Nat.mod_lt p (by norm_num : 56 > 0)
  interval_cases p % 56 <;> norm_num [OMA.S_oeis_a191017.S]
