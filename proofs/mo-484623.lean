import OMAStatements.S_mo_484623

open DirichletCharacter

theorem OMA.solution : type_of% @OMA.S_mo_484623.main := by
  intro M N _ _ hMN χ
  ext s
  change (0 < s.re ∧ s.re < 1 ∧ LFunction (changeLevel hMN χ) s = 0) ↔
    (0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0)
  by_cases h0 : 0 < s.re
  · by_cases h1 : s.re < 1
    · have hs : s ≠ 1 := fun h ↦ by simpa [h] using h1
      have hf : ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        have pp := Nat.prime_of_mem_primeFactors hp
        have hn : 1 < (p : ℝ) := by exact_mod_cast pp.one_lt
        have hlt : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := calc
          _ = ‖χ p‖ * (p : ℝ) ^ (-s.re) := by
            rw [norm_mul, Complex.norm_natCast_cpow_of_pos pp.pos, Complex.neg_re]
          _ ≤ (p : ℝ) ^ (-s.re) := mul_le_of_le_one_left (by positivity) (norm_le_one χ _)
          _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn (neg_neg_of_pos h0)
        intro he
        rw [← sub_eq_zero.mp he, norm_one] at hlt
        exact (lt_irrefl _ hlt)
      rw [LFunction_changeLevel hMN χ (Or.inr hs)]
      simp [h0, h1, mul_eq_zero, hf]
    · simp [h1]
  · simp [h0]
