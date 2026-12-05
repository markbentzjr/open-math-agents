import OMAStatements.S_oeis_a319197
import Mathlib

/-!
# A319197: 2^n divides Fibonacci(2^(n-2)*3*m)

Source of the Lean proof: the-omega-institute/trureturing, file(s)
D5/S1/Recurrence/LangFibDyadicIndexDivisibility.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: imports and options removed, and a final bridge to the statement added.
-/

section
namespace D5.S1.Recurrence.LangFibDyadicIndexDivisibility


theorem result (n m : ℕ) (hn : 3 ≤ n) :
    2 ^ n ∣ Nat.fib (2 ^ (n - 2) * 3 * m) := by
  induction n, hn using Nat.le_induction with
  | base =>
      norm_num only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul]
      simpa only [show Nat.fib 6 = 8 by decide] using
        Nat.fib_dvd 6 (6 * m) (dvd_mul_right 6 m)
  | succ n hn ih =>
      have hindex : 2 ^ (n + 1 - 2) * 3 * m =
          2 * (2 ^ (n - 2) * 3 * m) := by
        rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ]
        ring
      rw [hindex, Nat.fib_two_mul, pow_succ]
      apply mul_dvd_mul ih
      have heven : 2 ∣ Nat.fib (2 ^ (n - 2) * 3 * m) := by
        apply dvd_trans (b := 2 ^ n) _ ih
        simpa only [pow_one] using pow_dvd_pow 2 (show 1 ≤ n by omega)
      exact Nat.dvd_sub (dvd_mul_right 2 _) heven

end D5.S1.Recurrence.LangFibDyadicIndexDivisibility

end


theorem OMA.solution : type_of% @OMA.S_oeis_a319197.main := fun n m hn =>
  D5.S1.Recurrence.LangFibDyadicIndexDivisibility.result n m hn
