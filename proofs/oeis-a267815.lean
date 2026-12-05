import OMAStatements.S_oeis_a267815

open OMA.S_oeis_a267815 PowerSeries

def OMA.P267815 (t : ℕ) (x : ℤ) : Bool := if t = 0 then (if x = 0 then true else false) else (if x = -1 then false else true)

theorem OMA.solution : type_of% @OMA.S_oeis_a267815.main := by
  have S (t) : ∀ x, state t x = OMA.P267815 t x := by
    induction t <;> intro x <;> simp only [state, eca, *, OMA.P267815] <;> push_cast <;> split_ifs <;> first | rfl | (exfalso; omega) | simp [*]
  have F (n : ℕ) : (a (n + 1) : ℤ) * 9 = 10 ^ (2 * (n + 1) + 1) - 1 - 90 * 10 ^ (n + 1) := by
    simp only [a, S, OMA.P267815]
    push_cast
    rw [Finset.sum_congr rfl (g := fun k => (10 : ℤ) ^ (2 * (n + 1) - k) - if k = n then 10 ^ (n + 2) else 0)]
    · have := Finset.sum_range_reflect (fun k => (10 : ℤ) ^ k) (2 * (n + 1) + 1)
      simp only [Nat.add_sub_cancel] at this
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega), sub_mul, this]
      linear_combination geom_sum_mul (10 : ℤ) (2 * (n + 1) + 1)
    intro k _
    split_ifs <;> simp_all [show 2 * (n + 1) - n = n + 2 by omega] <;> omega
  have R (p : ℕ) : (a (p + 4) : ℤ) = 111 * a (p + 3) - 1110 * a (p + 2) + 1000 * a (p + 1) := by
    have h1 := F (p + 3); have h2 := F (p + 2); have h3 := F (p + 1); have h4 := F p
    ring_nf at *
    linarith
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
    simpa using R p
  rw [show ((1 - X) * (1 - 10 * X) * (1 - 100 * X) : ℤ⟦X⟧) = X^0 * C 1 + X^1 * C (-111) + X^2 * C 1110 + X^3 * C (-1000) by simp; ring,
    show (1 - 100 * X + 10000 * X ^ 2 - 10000 * X ^ 3 : ℤ⟦X⟧) = X^0 * C 1 + X^1 * C (-100) + X^2 * C 10000 + X^3 * C (-10000) by simp; ring]
  ext n
  simp only [mul_add, ← mul_assoc, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp
    linear_combination R m
