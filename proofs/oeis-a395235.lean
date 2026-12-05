import OMAStatements.S_oeis_a395235

/-! Wouter van Doorn, arXiv:2605.06697, Section 3.2. -/

namespace PowerfulPell

open OMA.S_oeis_a395235

/-- Multiplication by the Pell unit obtained from (8 + 3 √7)^7,
expressed in the basis 1, √343. -/
private def solutionPair : ℕ → ℕ × ℕ
  | 0 => (11427, 617)
  | n + 1 =>
    let (x, y) := solutionPair n
    (130576328 * x + 343 * 7050459 * y, 7050459 * x + 130576328 * y)

private theorem norm_two (n : ℕ) :
    (solutionPair n).1 ^ 2 = 343 * (solutionPair n).2 ^ 2 + 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (130576328 * (solutionPair n).1 + 343 * 7050459 * (solutionPair n).2) ^ 2 =
      343 * (7050459 * (solutionPair n).1 + 130576328 * (solutionPair n).2) ^ 2 + 2
    linear_combination ih

private theorem pair_positive (n : ℕ) :
    n + 2 ≤ (solutionPair n).1 ∧ 0 < (solutionPair n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 + 2 ≤ 130576328 * (solutionPair n).1 + 343 * 7050459 * (solutionPair n).2 ∧
      0 < 7050459 * (solutionPair n).1 + 130576328 * (solutionPair n).2
    omega

private theorem powerful (n : ℕ) (hn : 0 < n) : IsPowerful (343 * n ^ 2) := by
  refine ⟨by positivity, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with hd | hd
  · have h7 : p ∣ 7 := hp.dvd_of_dvd_pow (show p ∣ (7 : ℕ) ^ 3 from hd)
    have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7
    subst p
    exact dvd_mul_of_dvd_left (by decide) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2) _

theorem solution : type_of% @OMA.S_oeis_a395235.main := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have hpos := pair_positive n
  have hN := norm_two n
  refine ⟨343 * (solutionPair n).2 ^ 2, ⟨powerful _ hpos.2, (solutionPair n).1, by omega, by omega⟩, ?_⟩
  have h := Nat.mul_le_mul_left (solutionPair n).1 (show 2 ≤ (solutionPair n).1 by omega)
  rw [mul_two, ← pow_two] at h
  omega

end PowerfulPell

theorem OMA.solution : type_of% @OMA.S_oeis_a395235.main :=
  PowerfulPell.solution
