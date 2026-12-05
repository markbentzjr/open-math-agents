import OMAStatements.S_oeis_a129454

-- Original n=p=2 counterexample: @Genbox.
-- Every coordinate is 1, so the gcd product is 1; its valuation is 0 while the sum is 1.
open OMA.S_oeis_a129454 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a129454.main) := by
  intro h
  have e := h 2 2 Nat.prime_two
  norm_num [table, tupleGCD,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide] at e
  revert e
  decide
