import OMAStatements.S_oeis_a229616

open OMA.S_oeis_a229616

private lemma weight_identity (d : ℕ) :
    24 * (-1 : ℤ) ^ d * d + 12 * weight229616 d * d +
      12 * (if d % 3 = 0 then (-2 : ℤ) else 1) * d = 0 := by
  have h : d % 6 < 6 := Nat.mod_lt _ (by decide)
  rw [neg_one_pow_eq_ite]
  simp only [Nat.even_iff]
  have h2 : d % 2 = d % 6 % 2 := by omega
  have h3 : d % 3 = d % 6 % 3 := by omega
  interval_cases hd : d % 6 <;> simp [weight229616, hd, h2, h3] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a229616.main := by
  intro n
  by_cases hn : n = 0
  · simp [hn, A122858, A229616, A282031]
  · simp only [A122858, A229616, A282031, hn, if_false]
    calc
      -3 * (-8 * ∑ d ∈ n.divisors, (-1 : ℤ) ^ d * (d : ℤ)) -
          (-12 * ∑ d ∈ n.divisors, weight229616 d * (d : ℤ)) +
          4 * (3 * ∑ d ∈ n.divisors, (if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ)) =
          ∑ d ∈ n.divisors, (24 * (-1 : ℤ) ^ d * (d : ℤ) +
            12 * weight229616 d * (d : ℤ) +
            12 * (if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ)) := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum]
              ring_nf
              simp only [Finset.sum_neg_distrib]
              ring
      _ = 0 := by simp only [weight_identity, Finset.sum_const_zero]