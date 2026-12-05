import OMAStatements.S_oeis_a276513
import Mathlib

/-!
Disproof of the conjecture a(4) = 730610790 in OEIS A276513.

The entry's own data gives a(4) = 275867515 (found by Chai Wah Wu). Indeed
275867515 = 5 * 7 * 11 * 83 * 89 * 97 and 0.5 + 0.7 + 0.11 + 0.83 + 0.89 + 0.97 = 4,
so 275867515 lies in the set whose infimum is a(4), hence a(4) <= 275867515 < 730610790.
-/

namespace OMA.A276513Disproof

open OMA.S_oeis_a276513

theorem pf : (275867515 : ℕ).primeFactors = {5, 7, 11, 83, 89, 97} := by
  rw [show (275867515 : ℕ) = 5 * (7 * (11 * (83 * (89 * 97)))) by norm_num]
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h83 : Nat.Prime 83 := by norm_num
  have h89 : Nat.Prime 89 := by norm_num
  have h97 : Nat.Prime 97 := by norm_num
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    h5.primeFactors, h7.primeFactors, h11.primeFactors, h83.primeFactors,
    h89.primeFactors, h97.primeFactors]
  decide

theorem s_val : s 275867515 = 4 := by
  unfold s
  rw [pf]
  decide +kernel

theorem a4_le : a 4 ≤ 275867515 := by
  unfold a
  apply Nat.sInf_le
  refine ⟨by norm_num, ?_⟩
  rw [s_val]
  norm_num

end OMA.A276513Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276513.main) := by
  intro h
  have := OMA.A276513Disproof.a4_le
  rw [h] at this
  omega
