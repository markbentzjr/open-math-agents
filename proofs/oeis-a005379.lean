import OMAStatements.S_oeis_a005379

open OMA.S_oeis_a005379 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005379.main) := fun h => by
  have := congrArg (coeff 33) h
  rw [show gf * ((1 - X ^ 8) * (1 - X)) = gf - gf * X ^ 1 - gf * X ^ 8 + gf * X ^ 9 by ring,
    show (X ^ 2 * (1 + X ^ 3 + X ^ 6 + X + X ^ 4 + X ^ 7 - X ^ 8) : PowerSeries ℤ) =
      X ^ 2 + X ^ 5 + X ^ 8 + X ^ 3 + X ^ 6 + X ^ 9 - X ^ 10 by ring] at this
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, gf, coeff_mk] at this
  revert this
  decide +kernel
