import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4

/-! Algebraic proof via (A ^ 3 * Y ^ 2) ^ 2 = (A ^ 2 * Y) ^ 3 * Y (no prime case split). -/
-- Credit: @dynamicwebpaige

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4.H1 := by
  intro A Y hA hY h p hp
  obtain ⟨q, d, _⟩ := Nat.mem_primeFactors.mp hp
  have h2 := h p (q.mem_primeFactors (q.dvd_of_dvd_pow (n := 2) (d.trans ⟨A, by ring⟩)) (by positivity))
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (dvd_trans ⟨1, by ring⟩ ((pow_dvd_pow_of_dvd h2 3).trans ⟨Y, by ring⟩))
