import FormalConjectures.Wikipedia.RamanujanTau

open PowerSeries PowerSeries.WithPiTopology Finset

theorem OMA.solution : type_of% @RamanujanTau.τ_two := by
  obtain ⟨s, hs⟩ := by
    simpa using ((continuous_coeff ℤ 1).tendsto _).comp RamanujanTau.multipliable.hasProd
  have (t : Finset ℕ+) : coeff 1 (∏ i ∈ t, (1 - X ^ (i : ℕ) : ℤ⟦X⟧) ^ 24) =
      ∑ i ∈ t, coeff 1 ((1 - X ^ (i : ℕ) : ℤ⟦X⟧) ^ 24) := by
    induction t using Finset.induction_on <;> simp_all [coeff_one_mul, coeff_one, map_prod]
  rw [RamanujanTau.τ, RamanujanTau.Δ, show 2 = 1 + 1 from rfl, coeff_succ_X_mul,
    ← hs (insert 1 s) (subset_insert _ _), this]
  simp [coeff_one_pow, coeff_X_pow, @eq_comm ℕ 1]
