import OMAStatements.S_arxiv_2601_11376
import Mathlib

namespace OMA.P_arxiv_2601_11376

open OMA.S_arxiv_2601_11376

theorem main : ∀ k p q n : ℕ, 2 ≤ k → 0 < p → 0 < q → Nat.Coprime p q →
    (GenContFract.of ((k : ℝ) ^ (1 / 3 : ℝ))).convs n = (p : ℝ) / q →
    p ^ 3 ≠ k * q ^ 3 → gain k p q < 3 / 2 := by
  intro k p q _ hk hp hq _ _ hne
  let d := Nat.dist (p ^ 3) (k * q ^ 3)
  have hd : 1 ≤ d := by unfold d Nat.dist; omega
  have hpB : p < k * q * d := by
    by_cases h : p < k * q
    · exact lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ hd)
    · have hle : k * q ≤ p := by omega
      have hqp : q < p := by nlinarith [Nat.mul_le_mul_right q hk]
      have hsmall : k * q ^ 3 ≤ p * q ^ 2 := by
        calc
          k * q ^ 3 = (k * q) * q ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hle
      have hsq : q ^ 2 + 1 ≤ p ^ 2 := by nlinarith [Nat.pow_le_pow_left (show q + 1 ≤ p by omega) 2]
      have hgap : k * q ^ 3 + p ≤ p ^ 3 := by nlinarith [Nat.mul_le_mul_left p hsq]
      have hpd : p ≤ d := by unfold d Nat.dist; omega
      nlinarith [Nat.mul_le_mul_right q hk, Nat.mul_le_mul_right d (show 2 ≤ k * q by nlinarith [Nat.mul_le_mul_right q hk])]
  have hqB : q ≤ p * d := by
    by_cases h : q ≤ p
    · exact le_trans h (Nat.le_mul_of_pos_right _ hd)
    · have hpow : p ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hgap : p ^ 3 + q ≤ k * q ^ 3 := by
        nlinarith [Nat.mul_le_mul_right (q ^ 3) hk, Nat.le_self_pow (by decide : 3 ≠ 0) q]
      exact le_trans (show q ≤ d by unfold d Nat.dist; omega) (Nat.le_mul_of_pos_left _ hp)
  let B := d * q * k * p
  have hpsq : p ^ 2 < B := by
    dsimp [B]; nlinarith [Nat.mul_lt_mul_of_pos_right hpB hp]
  have hB : 1 < B := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) p]
  have hbound : (max (p ^ 3) (k * q ^ 3)) ^ 2 < B ^ 3 := by
    rcases le_total (k * q ^ 3) (p ^ 3) with h | h
    · rw [max_eq_left h]
      calc
        (p ^ 3) ^ 2 = (p ^ 2) ^ 3 := by ring
        _ < _ := Nat.pow_lt_pow_left hpsq (by decide)
    · rw [max_eq_right h]
      have hlt : k ^ 2 < k ^ 3 := by nlinarith [Nat.mul_le_mul_right (k ^ 2) hk, Nat.le_self_pow (by decide : 2 ≠ 0) k]
      calc
        (k * q ^ 3) ^ 2 = k ^ 2 * (q * q) ^ 3 := by ring
        _ < k ^ 3 * (q * q) ^ 3 := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        _ ≤ k ^ 3 * (q * (p * d)) ^ 3 := by gcongr
        _ = B ^ 3 := by dsimp [B]; ring
  let A := max (p ^ 3) (k * q ^ 3)
  have hA : 0 < A := lt_of_lt_of_le (pow_pos hp 3) (le_max_left _ _)
  have hr : (A : ℝ) ^ 2 < (B : ℝ) ^ 3 := by exact_mod_cast hbound
  have hlog := Real.log_lt_log (by positivity : 0 < (A : ℝ) ^ 2) hr
  rw [Real.log_pow, Real.log_pow] at hlog
  change Real.log (A : ℝ) / Real.log (B : ℝ) < 3 / 2
  apply (div_lt_iff₀ (Real.log_pos (by exact_mod_cast hB))).2
  push_cast at hlog
  linarith

end OMA.P_arxiv_2601_11376

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_11376.main := OMA.P_arxiv_2601_11376.main
