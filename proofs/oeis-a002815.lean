import OMAStatements.S_oeis_a002815
import Mathlib.Tactic.Ring

open PowerSeries OMA.S_oeis_a002815 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002815.main := by
  have ha (n : ℕ) : a (n+1) = a n + 1 + (n+1).primeCounting := by
    unfold a
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    ac_rfl
  have hp (n : ℕ) : (n+1).primeCounting = n.primeCounting + (if (n+1).Prime then 1 else 0) := by
    change Nat.count Nat.Prime (n+1+1) = Nat.count Nat.Prime (n+1) + _
    rw [Nat.count_succ]
  have c (f : PowerSeries ℤ) (n : ℕ) :
      coeff n (f * (1-X)) = coeff n f - (if n = 0 then 0 else coeff (n-1) f) := by
    rw [mul_sub, mul_one, map_sub]
    cases n <;> simp [coeff_zero_mul_X, coeff_succ_mul_X]
  rw [pow_two, ← mul_assoc]
  ext1 n
  simp only [c, coeff_mk]
  rcases n with _ | _ | n
  · simp [a, Nat.not_prime_zero]
  · simp [a, Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
      Nat.not_prime_zero, Nat.not_prime_one]
  · simp (disch := omega) [ha, hp]
    split <;> omega
