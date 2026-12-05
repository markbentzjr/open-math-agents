import OMAStatements.S_mo_275365

-- Problem: an "Abel type" identity (MathOverflow 275365)
-- Credit: @yhay81
-- Counterexample: n = 3, ℓ = 2. The left side is (3 - 4 + 1)^2 * C(3,1) = 0, the right side is 2.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275365.main) := by
  intro h
  have h32 := h 3 2 (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.Icc_self,
    Finset.sum_singleton] at h32
  norm_num [Nat.choose] at h32
