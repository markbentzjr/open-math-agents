import OMAStatements.S_oeis_a336597
import Mathlib

/-!
# Disproof of OEIS A336597 conjecture

At `n = 441 = 9 * 49`, both `k = 9` and `k = 49` are positive divisors of `441` satisfying
`positiveCount 441 k = k * negativeCount 441 k` (specifically `positiveCount 441 9 = 9`,
`negativeCount 441 9 = 1`, `positiveCount 441 49 = 49`, `negativeCount 441 49 = 1`).
This contradicts the claimed uniqueness of a qualifying divisor `k` for `n = 441`.
-/

namespace OMA.A336597Disproof

open OMA.S_oeis_a336597

private def modPow (b k m : ℕ) : ℕ :=
  match k with
  | 0 => 1 % m
  | k + 1 => (b * modPow b k m) % m

private lemma modPow_eq (b k m : ℕ) : modPow b k m = b ^ k % m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [modPow, ih, pow_succ', Nat.mul_mod_mod]

private def countRange (p : ℕ → Bool) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countRange p base n + if p (base + n) then 1 else 0

private lemma countRange_add (p : ℕ → Bool) (base a b : ℕ) :
    countRange p base (a + b) = countRange p base a + countRange p (base + a) b := by
  induction b with
  | zero => simp [countRange]
  | succ b ih =>
    rw [← Nat.add_assoc, countRange, ih, countRange, Nat.add_assoc base a b, Nat.add_assoc]

private def countBlocks (p : ℕ → Bool) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | rows + 1 => countBlocks p B rows + countRange p (rows * B) B

private lemma countBlocks_eq (p : ℕ → Bool) (B rows : ℕ) :
    countBlocks p B rows = countRange p 0 (rows * B) := by
  induction rows with
  | zero => simp [countBlocks, countRange]
  | succ rows ih =>
    rw [countBlocks, ih, Nat.succ_mul, countRange_add, Nat.zero_add]

private lemma card_filter_range (p : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun m => p m = true)).card = countRange p 0 n := by
  induction n with
  | zero => simp [countRange]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, countRange, Nat.zero_add]
    by_cases h : p n = true
    · simp [h, Finset.mem_filter, Finset.mem_range, ih]
    · simp [h, ih]

private lemma positiveCount_441_eq (k : ℕ) :
    positiveCount 441 k = countBlocks (fun m => decide (modPow m k 441 = m)) 21 21 := by
  rw [countBlocks_eq]
  change positiveCount 441 k = countRange (fun m => decide (modPow m k 441 = m)) 0 441
  rw [positiveCount, ← card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro m hm
  have hm441 : m < 441 := Finset.mem_range.mp hm
  rw [decide_eq_true_eq, modPow_eq, Int.ModEq, ← Int.natCast_pow, ← Int.natCast_mod,
    ← Int.natCast_mod, Int.natCast_inj, Nat.mod_eq_of_lt hm441]

private lemma negativeCount_441_eq (k : ℕ) :
    negativeCount 441 k = countBlocks (fun m => decide ((modPow m k 441 + m) % 441 = 0)) 21 21 := by
  rw [countBlocks_eq]
  change negativeCount 441 k =
    countRange (fun m => decide ((modPow m k 441 + m) % 441 = 0)) 0 441
  rw [negativeCount, ← card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro m _
  rw [decide_eq_true_eq, modPow_eq, Nat.mod_add_mod, ← Nat.dvd_iff_mod_eq_zero,
    ← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]
  have heq : (m : ℤ) - (-((m : ℤ) ^ k)) = ((m ^ k + m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq]

private lemma pos_441_9 : positiveCount 441 9 = 9 := by
  rw [positiveCount_441_eq]
  decide

private lemma neg_441_9 : negativeCount 441 9 = 1 := by
  rw [negativeCount_441_eq]
  decide

private lemma modPow_49 (m : ℕ) :
    modPow m 49 441 = modPow (modPow m 7 441) 7 441 := by
  rw [modPow_eq, modPow_eq, modPow_eq, ← Nat.pow_mod, ← pow_mul]

private lemma pos_441_49 : positiveCount 441 49 = 49 := by
  rw [positiveCount_441_eq]
  have hfn : (fun m => decide (modPow m 49 441 = m)) =
      (fun m => decide (modPow (modPow m 7 441) 7 441 = m)) := by
    funext m; simp [modPow_49]
  rw [hfn]
  decide

private lemma neg_441_49 : negativeCount 441 49 = 1 := by
  rw [negativeCount_441_eq]
  have hfn : (fun m => decide ((modPow m 49 441 + m) % 441 = 0)) =
      (fun m => decide ((modPow (modPow m 7 441) 7 441 + m) % 441 = 0)) := by
    funext m; simp [modPow_49]
  rw [hfn]
  decide

theorem result : ¬ (∀ n : ℕ, 1 ≤ n → ((∃! k : ℕ, Qualifies n k) ∨ ¬ ∃ k : ℕ, Qualifies n k)) := by
  intro h
  have h9 : Qualifies 441 9 :=
    ⟨by norm_num, by norm_num, by rw [neg_441_9]; norm_num, by rw [pos_441_9, neg_441_9]⟩
  have h49 : Qualifies 441 49 :=
    ⟨by norm_num, by norm_num, by rw [neg_441_49]; norm_num, by rw [pos_441_49, neg_441_49]⟩
  rcases h 441 (by norm_num) with ⟨k, _, hk_uniq⟩ | hno
  · have hk9 : 9 = k := hk_uniq 9 h9
    have hk49 : 49 = k := hk_uniq 49 h49
    omega
  · exact hno ⟨9, h9⟩

end OMA.A336597Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336597.main) :=
  OMA.A336597Disproof.result
