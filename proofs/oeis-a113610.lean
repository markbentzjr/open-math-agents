import OMAStatements.S_oeis_a113610

open OMA.S_oeis_a113610 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113610.main) := fun h => by
  have q {n p} (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) : prime n = p := by
    rw [prime, ← hc, Nat.nth_count hp]
  have b : prime 12 = 37 := q (by decide) (by decide)
  have c : prime 13 = 41 := q (by decide) (by decide)
  have d : prime 14 = 43 := q (by decide) (by decide)
  have e : prime 15 = 47 := q (by decide) (by decide)
  have := h 12 (by decide) (by rw [a, a, b, c, d]; decide +kernel) (by rw [a, a, c, d, e]; decide +kernel)
  rw [c, b] at this
  omega
