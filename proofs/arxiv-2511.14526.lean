import OMAStatements.S_arxiv_2511_14526
import Mathlib

-- Problem: arXiv 2511.14526 (Dirichlet's theorem on primes in arithmetic progressions)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! This is Dirichlet's theorem, which Mathlib proves (Mathlib.NumberTheory.LSeries.PrimesInAP,
via the non-vanishing of Dirichlet L-functions at s = 1). We apply it with modulus d ≠ 0. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14526.main := by
  intro a d hd h
  exact Nat.infinite_setOfPred_prime_and_modEq (Nat.pos_iff_ne_zero.mp hd) h
