import OMAStatements.S_mo_345716

open OMA.S_mo_345716

-- Original proof by @ivillar.
-- Over a prime field of order 3 modulo 4, a zero of x² + y² has y = 0.
theorem OMA.solution : type_of% @OMA.S_mo_345716.main := by
  intro N
  obtain ⟨p, hN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (q := 4) (a := 3) (by decide) (by decide)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, 2, hp, hN, le_rfl, rfl, 0, ![0, 1], 0, ?_, ⟨1, by simp⟩, ?_⟩
  · intro h
    have := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ZMod p)) h
    simp [quadratic, Fin.sum_univ_two] at this
  · intro x h
    simp [quadratic, Fin.sum_univ_two] at h
    simp [linear, Fin.sum_univ_two]
    by_contra hy
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := x 0 / x 1) ?_ hmod
    field_simp
    linear_combination h
