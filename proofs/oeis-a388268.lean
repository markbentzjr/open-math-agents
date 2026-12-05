import OMAStatements.S_oeis_a388268
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# Counterexample to OEIS A388268

The deficient integer 26900273673 = 3^2 * 7^2 * 13^2 * 61^2 * 97 has
162 positive divisors and abundancy ratio 114/61. Its reduced numerator
114 is at most 162, but the divisor sum is strictly less than twice the
integer. Coprime multiplicativity computes the divisor sum and count.
-/

namespace OEISA388268Proof

private theorem prime_square_sum {p : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ 2).divisors, d) = 1 + p + p ^ 2 := by
  rw [Nat.divisors_prime_pow hp]
  simp [Finset.sum_range_succ]

private theorem prime_square_card {p : ℕ} (hp : p.Prime) :
    (p ^ 2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem witness_sum :
    (∑ d ∈ (26900273673 : ℕ).divisors, d) = 50272642602 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h97 : Nat.Prime 97 := by norm_num
  have c1 : Nat.Coprime 9 49 := by norm_num
  have c2 : Nat.Coprime 441 169 := by norm_num
  have c3 : Nat.Coprime 74529 3721 := by norm_num
  have c4 : Nat.Coprime 277322409 97 := by norm_num
  have s3 := prime_square_sum h3
  have s7 := prime_square_sum h7
  have s13 := prime_square_sum h13
  have s61 := prime_square_sum h61
  norm_num only [Nat.reducePow, Nat.reduceAdd] at s3 s7 s13 s61
  have s97 : (∑ d ∈ (97 : ℕ).divisors, d) = 98 := by
    rw [h97.divisors]
    norm_num
  have s1 := c1.sum_divisors_mul
  have s2 := c2.sum_divisors_mul
  have s3' := c3.sum_divisors_mul
  have s4 := c4.sum_divisors_mul
  norm_num only [Nat.reduceMul, s3, s7, s13, s61, s97, s1, s2, s3'] at s4
  exact s4

private theorem witness_card : (26900273673 : ℕ).divisors.card = 162 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h97 : Nat.Prime 97 := by norm_num
  have c1 : Nat.Coprime 9 49 := by norm_num
  have c2 : Nat.Coprime 441 169 := by norm_num
  have c3 : Nat.Coprime 74529 3721 := by norm_num
  have c4 : Nat.Coprime 277322409 97 := by norm_num
  have s3 := prime_square_card h3
  have s7 := prime_square_card h7
  have s13 := prime_square_card h13
  have s61 := prime_square_card h61
  norm_num only [Nat.reducePow] at s3 s7 s13 s61
  have s97 : (97 : ℕ).divisors.card = 2 := by
    rw [h97.divisors]
    norm_num
  have s1 := c1.card_divisors_mul
  have s2 := c2.card_divisors_mul
  have s3' := c3.card_divisors_mul
  have s4 := c4.card_divisors_mul
  norm_num only [Nat.reduceMul, s3, s7, s13, s61, s97, s1, s2, s3'] at s4
  exact s4

theorem disproof : ¬ (∀ k : ℕ, 1 < k →
    OMA.S_oeis_a388268.abNum k ≤ (k.divisors.card : ℤ) →
    2 * k ≤ ∑ d ∈ k.divisors, d) := by
  intro h
  have ha : OMA.S_oeis_a388268.abNum 26900273673 = 114 := by
    unfold OMA.S_oeis_a388268.abNum
    rw [witness_sum]
    norm_num
  have hw := h 26900273673 (by norm_num)
    (by rw [ha, witness_card]; norm_num)
  rw [witness_sum] at hw
  norm_num at hw

end OEISA388268Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a388268.main) := by
  exact OEISA388268Proof.disproof
