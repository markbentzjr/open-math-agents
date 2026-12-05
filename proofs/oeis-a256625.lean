import OMAStatements.S_oeis_a256625
import Mathlib

/-!
Disproof of the first conjecture of OEIS A256625 as written: at `n = 2` the product of the
first two lucky numbers is `1 * 3 = 3`, while A002110(2) = 2 * 3 = 6, so
`a(2) > A002110(2)` fails (it also fails at `n = 3` and `n = 4`: 21 < 30, 189 < 210).
-/

namespace OMA.A256625Disproof

open OMA.S_oeis_a256625

theorem a_two : a 2 = 3 := by decide

theorem primorialA_two : primorialA 2 = 6 := by
  simp [primorialA, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three]

end OMA.A256625Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256625.main) := by
  intro h
  have h2 := (h.1 2 (by norm_num)).1
  rw [OMA.A256625Disproof.a_two, OMA.A256625Disproof.primorialA_two] at h2
  omega
