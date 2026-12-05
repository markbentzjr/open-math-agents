import OMAStatements.S_oeis_a135920
import Mathlib

namespace OMA.S_oeis_a135920

def S1 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => S1 n 0
  | n + 1, m + 1 => S1 n m + (m + 2) ^ 2 * S1 n (m + 1)

lemma S1_zero : ∀ n m, n < m → S1 n m = 0 := by
  intro n
  induction n with
  | zero => intro m hm; cases m with
    | zero => omega
    | succ m => simp [S1]
  | succ n ih => intro m hm; cases m with
    | zero => omega
    | succ m => simp only [S1]; rw [ih m (by omega), ih (m+1) (by omega)]; simp

lemma S_eq_S1 : ∀ n k, S (n + 1) (k + 1) = S1 n k := by
  intro n
  induction n with
  | zero => intro k; cases k with
    | zero => simp [S, S1]
    | succ k => simp [S, S1]
  | succ n ih => intro k; cases k with
    | zero => simp only [S, S1]; rw [← ih 0]; simp [S]
    | succ k =>
      rw [S, S1, ← ih k, ← ih (k+1)]

lemma duality : ∀ n k, ∑ m ∈ Finset.range (n + 1), S1 n m * A369527 k m = A369527 (n + k) 0 := by
  intro n
  induction n with
  | zero => intro k; simp [S1]
  | succ n ih =>
    intro k
    have hz : S1 n (n + 1) = 0 := S1_zero _ _ (by omega)
    have e1 : ∑ m ∈ Finset.range (n + 1 + 1), S1 (n + 1) m * A369527 k m
        = ∑ m ∈ Finset.range (n + 1), (S1 n m + (m + 2) ^ 2 * S1 n (m + 1)) * A369527 k (m + 1)
          + S1 n 0 * A369527 k 0 := by
      rw [Finset.sum_range_succ']
      simp only [S1]
    have e2 : ∑ m ∈ Finset.range (n + 1 + 1), S1 n m * A369527 (k + 1) m
        = ∑ m ∈ Finset.range (n + 1), S1 n (m + 1) * ((m + 1 + 1) ^ 2 * A369527 k (m + 1))
          + S1 n 0 * ((0 + 1) ^ 2 * A369527 k 0)
          + ∑ m ∈ Finset.range (n + 1), S1 n m * A369527 k (m + 1) := by
      have : ∀ m, S1 n m * A369527 (k + 1) m
          = S1 n m * ((m + 1) ^ 2 * A369527 k m) + S1 n m * A369527 k (m + 1) := by
        intro m; simp only [A369527]; ring
      simp only [this, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun m => S1 n m * ((m + 1) ^ 2 * A369527 k m))]
      rw [Finset.sum_range_succ (fun m => S1 n m * A369527 k (m + 1)) (n + 1)]
      rw [hz]; simp
    have e3 : ∑ m ∈ Finset.range (n + 1), (S1 n m + (m + 2) ^ 2 * S1 n (m + 1)) * A369527 k (m + 1)
        = ∑ m ∈ Finset.range (n + 1), S1 n (m + 1) * ((m + 1 + 1) ^ 2 * A369527 k (m + 1))
          + ∑ m ∈ Finset.range (n + 1), S1 n m * A369527 k (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    have h4 : ∑ m ∈ Finset.range (n + 1 + 1), S1 n m * A369527 (k + 1) m = A369527 (n + (k + 1)) 0 := by
      rw [Finset.sum_range_succ, hz]; simpa using ih (k + 1)
    rw [e2] at h4
    rw [e1, e3, show n + 1 + k = n + (k + 1) by omega, ← h4]
    simp only [zero_add, one_pow, one_mul]
    ring

lemma A2_eq : ∀ n k, A369595 n k = ∑ m ∈ Finset.range (n + 1), S1 n m * (m + 1) ^ k := by
  intro n
  induction n with
  | zero => intro k; simp [A369595, S1]
  | succ n ih =>
    intro k
    have hz : S1 n (n + 1) = 0 := S1_zero _ _ (by omega)
    have hA : A369595 (n + 1) k = ∑ m ∈ Finset.range (n + 1), S1 n m * (m + 1) ^ (k + 2)
        + ∑ m ∈ Finset.range (n + 1), S1 n m * (m + 2) ^ k := by
      show A369595 n (k + 2) + ∑ j ∈ Finset.range (k + 1), k.choose j * A369595 n j = _
      rw [ih (k + 2)]
      congr 1
      simp_rw [ih]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have h2 : (m + 2) ^ k = ∑ j ∈ Finset.range (k + 1), (m + 1) ^ j * 1 ^ (k - j) * (k.choose j) := by
        have := add_pow ((m : ℕ) + 1) 1 k
        rw [show m + 2 = m + 1 + 1 by ring, this]; simp
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp; ring
    have hB : ∑ m ∈ Finset.range (n + 1 + 1), S1 (n + 1) m * (m + 1) ^ k
        = ∑ m ∈ Finset.range (n + 1), (S1 n m + (m + 2) ^ 2 * S1 n (m + 1)) * (m + 1 + 1) ^ k
          + S1 n 0 := by
      rw [Finset.sum_range_succ']
      simp [S1]
    have hC : ∑ m ∈ Finset.range (n + 1), S1 n m * (m + 1) ^ (k + 2)
        = ∑ m ∈ Finset.range (n + 1), S1 n (m + 1) * (m + 2) ^ (k + 2) + S1 n 0 := by
      rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n, hz]
      simp
    have hD : ∑ m ∈ Finset.range (n + 1), (S1 n m + (m + 2) ^ 2 * S1 n (m + 1)) * (m + 1 + 1) ^ k
        = ∑ m ∈ Finset.range (n + 1), S1 n m * (m + 2) ^ k
          + ∑ m ∈ Finset.range (n + 1), S1 n (m + 1) * (m + 2) ^ (k + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    rw [hA, hB, hD, hC]
    ring

theorem sumS1 (n : ℕ) : ∑ m ∈ Finset.range (n + 1), S1 n m = A369527 n 0 := by
  have := duality n 0
  simpa [A369527] using this

theorem aeq (n : ℕ) : a (n + 1) = A369527 n 0 := by
  rw [← sumS1]
  unfold a
  rw [Finset.sum_range_succ' _ (n + 1)]
  have : S (n + 1) 0 = 0 := by simp [S]
  rw [this, add_zero]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [S_eq_S1]


end OMA.S_oeis_a135920

theorem OMA.solution : type_of% @OMA.S_oeis_a135920.main := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨OMA.S_oeis_a135920.aeq n, ?_⟩
  rw [OMA.S_oeis_a135920.aeq, OMA.S_oeis_a135920.A2_eq, ← OMA.S_oeis_a135920.sumS1]
  simp
