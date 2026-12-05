import OMAStatements.S_oeis_a218980

open OMA.S_oeis_a218980

theorem OMA.solution : type_of% @OMA.S_oeis_a218980.main := by
  refine Set.infinite_iff_exists_gt.2 fun n => ?_
  obtain ⟨p, hp, hpr, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max n 5) (q := 3) (a := 2) (by decide) (by decide)
  refine ⟨p, ⟨by omega, ?_⟩, by omega⟩
  rintro ⟨x, y, z, hx, hy, hz, e, h⟩
  have s (u) : sigma u = ∑ i ∈ u.properDivisors, i + u := by
    rw [sigma, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have k (u) : u ≤ sigma u ∧ (u ≤ 1 ∨ u + 1 ≤ sigma u) ∧ (u ≤ 3 ∨ ¬ 3 ∣ u ∨ u + 4 ≤ sigma u) := by
    rw [s]
    have t (t : Finset ℕ) (h : t ⊆ u.properDivisors) := Finset.sum_le_sum_of_subset (f := id) h
    refine ⟨by omega, or_iff_not_imp_left.2 fun h => ?_, or_iff_not_imp_left.2 fun h => or_iff_not_imp_left.2 fun h3 => ?_⟩
    · have := t {1} (by simp; omega)
      simp at this
      omega
    · have := t {1, 3} (by simp [Finset.insert_subset_iff, Nat.mem_properDivisors]; omega)
      simp at this
      omega
  rw [s, hpr.properDivisors] at h
  have := k x
  have := k y
  have := k z
  unfold Nat.ModEq at hm
  simp at h
  omega
