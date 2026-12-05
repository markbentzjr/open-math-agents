import OMAStatements.S_oeis_a160481
import Mathlib

namespace OMA.S_oeis_a160481

theorem beta_row1 (n : ℕ) (hn : 1 ≤ n) :
    beta (n + 1) 1 = (2 * (n : ℤ) - 1) ^ 2 * beta n 1 - ((2 * n - 2).factorial : ℤ) := by
  have : ¬ n ≤ 0 := by omega
  simp [beta, this]

theorem beta_rec (n m : ℕ) (hm : 1 ≤ m) (hlt : m < n) :
    beta (n + 1) (m + 1) = (2 * (n : ℤ) - 1) ^ 2 * beta n (m + 1) - beta n m := by
  have h1 : ¬ n ≤ m := by omega
  have h2 : m ≠ 0 := by omega
  simp [beta, h1, h2]

theorem beta_diag (n : ℕ) (hn : 1 ≤ n) : beta n n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [beta]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = ∑ i ∈ Finset.range (n - 1), beta n (i + 1) := by
  unfold a
  have : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, beta n m = ∑ i ∈ Finset.range N, beta n (i + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  exact this (n - 1)

theorem a_rec (n : ℕ) (hn : 2 ≤ n) :
    a (n + 1) = (4 * (n : ℤ) * ((n : ℤ) - 1)) * a n - ((2 * n - 2).factorial : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_eq (k + 1 + 1) (by omega), a_eq (k + 1) (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  have hsum : ∑ i ∈ Finset.range k, beta (k + 1 + 1) (i + 1 + 1) =
      (2 * ((k + 1 : ℕ) : ℤ) - 1) ^ 2 * ∑ i ∈ Finset.range k, beta (k + 1) (i + 1 + 1)
        - ∑ i ∈ Finset.range k, beta (k + 1) (i + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    exact beta_rec (k + 1) (i + 1) (by omega) (by omega)
  have hshift : ∑ i ∈ Finset.range (k + 1), beta (k + 1) (i + 1) =
      ∑ i ∈ Finset.range k, beta (k + 1) (i + 1 + 1) + beta (k + 1) 1 := by
    rw [Finset.sum_range_succ']
  have hk : ∑ i ∈ Finset.range (k + 1), beta (k + 1) (i + 1) =
      ∑ i ∈ Finset.range k, beta (k + 1) (i + 1) := by
    rw [Finset.sum_range_succ, beta_diag (k + 1) (by omega)]; simp
  rw [hsum]
  have h1 := beta_row1 (k + 1) (by omega)
  simp only [zero_add] at *
  push_cast at *
  rw [h1]
  have : ∑ i ∈ Finset.range k, beta (k + 1) (i + 1 + 1) =
      ∑ i ∈ Finset.range k, beta (k + 1) (i + 1) - beta (k + 1) 1 := by linarith
  rw [this]
  have e : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [e]
  ring

theorem closed (n : ℕ) (hn : 2 ≤ n) :
    a n = ((2 * n - 3).factorial : ℤ)
      - 2 ^ (2 * n - 3) * ((n - 1).factorial : ℤ) * ((n - 2).factorial : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : a 2 = -1 := by
      rw [a_eq 2 (by norm_num)]; decide
    rw [this]; decide
  | succ n hn ih =>
    rw [a_rec n hn, ih]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have e1 : 2 * (k + 2 + 1) - 3 = 2 * k + 3 := by omega
    have e2 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
    have e3 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
    have e4 : k + 2 + 1 - 1 = k + 2 := by omega
    have e5 : k + 2 + 1 - 2 = k + 1 := by omega
    have e6 : k + 2 - 1 = k + 1 := by omega
    have e7 : k + 2 - 2 = k := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    have f1 : ((2 * k + 3).factorial : ℤ) = (2 * k + 3) * (2 * k + 2) * ((2 * k + 1).factorial : ℤ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have f2 : ((2 * k + 2).factorial : ℤ) = (2 * k + 2) * ((2 * k + 1).factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f3 : ((k + 2).factorial : ℤ) = (k + 2) * ((k + 1).factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f4 : ((k + 1).factorial : ℤ) = (k + 1) * (k.factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have p1 : (2:ℤ) ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by rw [pow_add, pow_add]; ring
    push_cast
    rw [f1, f2, f3, p1, f4]
    ring

end OMA.S_oeis_a160481

theorem OMA.solution : type_of% @OMA.S_oeis_a160481.main := OMA.S_oeis_a160481.closed
