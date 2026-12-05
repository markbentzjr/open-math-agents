import OMAStatements.S_oeis_a194001
import Mathlib

/-!
Proof of the A194001 factorization: the row entry h[m][t] equals Sum_{s=1..m-t} F(s) F(s+t+1),
which has a closed product form by induction; then compare the two sides in pairs of terms.
-/

namespace OMA.P_oeis_a194001

open Finset OMA.S_oeis_a194001

/-- Sum_{s=1..M} F(s) F(s+t+1), shifted to start at 0. -/
def G (M t : ℕ) : ℕ := ∑ s ∈ range M, Nat.fib (s + 1) * Nat.fib (s + t + 2)

theorem G_spec (t M : ℕ) : (Even M → G M t = Nat.fib (M + t + 2) * Nat.fib M) ∧
    (Odd M → G M t = Nat.fib (M + t + 1) * Nat.fib (M + 1)) := by
  induction M with
  | zero => simp [G]
  | succ M ih =>
    have hs : G (M + 1) t = G M t + Nat.fib (M + 1) * Nat.fib (M + t + 2) := by
      simp [G, sum_range_succ]
    constructor
    · intro he
      have ho : Odd M := by grind
      rw [hs, ih.2 ho]
      have e1 : Nat.fib (M + 1 + t + 2) = Nat.fib (M + t + 1) + Nat.fib (M + t + 2) := by
        have e3 : M + 1 + t + 2 = (M + t + 1) + 2 := by ring
        rw [e3]
        exact Nat.fib_add_two
      rw [e1]
      ring
    · intro ho
      have he : Even M := by grind
      rw [hs, ih.1 he]
      have e1 : M + 1 + t + 1 = M + t + 2 := by ring
      have e2 : Nat.fib (M + 1 + 1) = Nat.fib M + Nat.fib (M + 1) := Nat.fib_add_two (n := M)
      rw [e1, e2]
      ring

theorem h_reflect (m t : ℕ) : h m t = ∑ j ∈ range m, Nat.fib (j + 2) * p1 j t := by
  unfold h
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' : j < m := mem_range.mp hj
  have e1 : m - 1 - (m - 1 - j) = j := by omega
  have e2 : m - (m - 1 - j) + 1 = j + 2 := by omega
  have e3 : m - 1 - j ≤ m := by omega
  rw [e1]
  simp only [p1, if_pos e3, e2]

theorem h_eq (t M : ℕ) : h (t + M) t = G M t := by
  rw [h_reflect]
  induction M with
  | zero =>
    simp only [G, add_zero, range_zero, sum_empty]
    apply sum_eq_zero
    intro j hj
    have hj' : j < t := mem_range.mp hj
    have : ¬ t ≤ j := by omega
    simp [p1, this]
  | succ M ih =>
    rw [← add_assoc, sum_range_succ, ih]
    have e : t + M - t + 1 = M + 1 := by omega
    have e' : M + t + 2 = t + M + 2 := by ring
    simp only [G, sum_range_succ, p1, if_pos (Nat.le_add_right t M), e, e']
    ring

theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

end OMA.P_oeis_a194001

open OMA.P_oeis_a194001 Finset OMA.S_oeis_a194001 in
theorem OMA.solution : type_of% @OMA.S_oeis_a194001.main := by
  rintro n ⟨q, rfl⟩
  have e0 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  have e1 : 2 * q + 1 + 1 = 2 * (q + 1) := by ring
  rw [e0]
  unfold r
  rw [← sum_range_reflect, e1, sum_pairs, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i < q + 1 := mem_range.mp hi
  obtain ⟨e, rfl⟩ : ∃ e, q = i + e := ⟨q - i, by omega⟩
  have a1 : 2 * (i + e + 1) - 1 - (2 * i) = 2 * e + 1 := by omega
  have a2 : 2 * (i + e + 1) - 1 - (2 * i + 1) = 2 * e := by omega
  have a3 : 2 * (i + e + 1) - 1 - (2 * e + 1) = 2 * i := by omega
  have a4 : 2 * (i + e + 1) - 1 - (2 * e) = 2 * i + 1 := by omega
  have b1 : h (2 * (i + e + 1)) (2 * e + 1) = Nat.fib (2 * (i + e) + 1 + 2) * Nat.fib (2 * i + 2) := by
    have : 2 * (i + e + 1) = (2 * e + 1) + (2 * i + 1) := by omega
    rw [this, h_eq, (G_spec _ _).2 ⟨i, rfl⟩]
    congr 2
    ring
  have b2 : h (2 * (i + e + 1)) (2 * e) = Nat.fib (2 * (i + e) + 1 + 3) * Nat.fib (2 * i + 2) := by
    have : 2 * (i + e + 1) = (2 * e) + (2 * i + 2) := by omega
    rw [this, h_eq, (G_spec _ _).1 ⟨i + 1, by ring⟩]
    congr 2
    ring
  rw [a1, a2, a3, a4, b1, b2]
  push_cast
  simp only [Polynomial.C_mul]
  ring
