import OMAStatements.S_oeis_a215461
import Mathlib

-- Take p = 2 * (n % 3) + 3, one of 3, 5, 7. Then q = 2 * n - p is an odd multiple of 3 that is at least 9.
theorem OMA.solution : type_of% @OMA.S_oeis_a215461.main := fun n hn =>
  ⟨2 * (n % 3) + 3, 3 * ((2 * n - 2 * (n % 3) - 3) / 3), ⟨n % 3 + 1, by omega⟩, ⟨n - n % 3 - 2, by omega⟩,
    by rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h] <;> norm_num,
    Nat.not_prime_mul (by omega) (by omega), by omega⟩
