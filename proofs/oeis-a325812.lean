import OMAStatements.S_oeis_a325812

open OMA.S_oeis_a325812

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325812.main) := by
  intro h
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p29 : Nat.Prime 29 := by decide
  have hk : (13017375 : ℕ) = 3 ^ 3 * 5 ^ 3 * 7 * 19 * 29 := by norm_num
  have hf : (13017375 : ℕ).factorization =
      Finsupp.single 3 3 + Finsupp.single 5 3 + Finsupp.single 7 1 +
      Finsupp.single 19 1 + Finsupp.single 29 1 := by
    rw [hk]
    simp (disch := norm_num) only [Nat.factorization_mul, p3.factorization_pow,
      p5.factorization_pow, p7.factorization, p19.factorization, p29.factorization]
  have hp : (13017375 : ℕ).primeFactors = {3, 5, 7, 19, 29} := by
    rw [← Nat.support_factorization, hf]
    rw [Finsupp.support_add_eq_union, Finsupp.support_add_eq_union,
      Finsupp.support_add_eq_union, Finsupp.support_add_eq_union]
    simp
  have hu : usigma 13017375 = 16934400 := by
    norm_num [usigma, hp, hf, Finset.prod_insert, Finsupp.single_apply]
  have hs : ArithmeticFunction.sigma 1 13017375 = 29952000 := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (by decide : (13017375 : ℕ) ≠ 0), hp]
    norm_num [hf, Finset.prod_insert, Finset.sum_range_succ, Finsupp.single_apply]
  have hm : InSeq 13017375 := by
    unfold InSeq nonUnitarySigma
    rw [hu, hs]
    decide
  exact (by decide : ¬ Even (13017375 : ℕ)) (h 13017375 (by decide) hm)
