import OMAStatements.S_oeis_a317849

/-! With b(n) = Sum_{k<n} (C(n-k,2)+1) F(2k+2) (the same sum reindexed), the auxiliary sums
Sum_{k<n} F(2k+2) = F(2n+1) - 1 and Sum_{k<n} (n-k) F(2k+2) = F(2n+2) - n - 1 give
2 b(n) + n(n+1) + 4 = 4 F(2n+1) by induction. The closed forms follow, A001519(n+1) being
F(2n+1); the g.f. follows from the order-5 recurrence that this closed form satisfies. -/

namespace OMAA317849Helpers

open PowerSeries OMA.S_oeis_a317849

theorem sumF (n : ℕ) : ∑ k ∈ Finset.range n, Nat.fib (2 * k + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih,
      show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two (n := 2 * n + 1)]

theorem sumW (n : ℕ) :
    ∑ k ∈ Finset.range n, (n - k) * Nat.fib (2 * k + 2) + n + 1 = Nat.fib (2 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range n, (n + 1 - k) * Nat.fib (2 * k + 2) =
        ∑ k ∈ Finset.range n, (n - k) * Nat.fib (2 * k + 2) +
          ∑ k ∈ Finset.range n, Nat.fib (2 * k + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - k = (n - k) + 1 by omega]
      ring
    have h2 := sumF n
    have h3 : Nat.fib (2 * (n + 1) + 2) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, Nat.fib_add_two]
    have h4 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * n + 3 = (2 * n + 1) + 2 by ring, Nat.fib_add_two]
    rw [Finset.sum_range_succ, h1, h3, h4, show n + 1 - n = 1 by omega]
    omega

theorem closedB (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, ((n - k).choose 2 + 1) * Nat.fib (2 * k + 2) + n * (n + 1) + 4 =
      4 * Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range n, ((n + 1 - k).choose 2 + 1) * Nat.fib (2 * k + 2) =
        ∑ k ∈ Finset.range n, ((n - k).choose 2 + 1) * Nat.fib (2 * k + 2) +
          ∑ k ∈ Finset.range n, (n - k) * Nat.fib (2 * k + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have h2 := sumW n
    have h3 : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two]
    rw [Finset.sum_range_succ, h1, h3, show n + 1 - n = 1 by omega]
    simp only [show (1 : ℕ).choose 2 = 0 by rfl]
    nlinarith

theorem a_eq (n : ℕ) :
    a n = ∑ k ∈ Finset.range n, ((n - k).choose 2 + 1) * Nat.fib (2 * k + 2) := by
  rw [a, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show n + 1 - (1 + k) = n - k by omega, show 2 * (1 + k) = 2 * k + 2 by ring]

theorem closedA (n : ℕ) : 2 * (a n : ℤ) = 4 * Nat.fib (2 * n + 1) - n * (n + 1) - 4 := by
  have h := closedB n
  rw [← a_eq] at h
  have h' : ((2 * a n + n * (n + 1) + 4 : ℕ) : ℤ) = ((4 * Nat.fib (2 * n + 1) : ℕ) : ℤ) := by
    rw [h]
  push_cast at h'
  linarith

theorem A001519_eq (n : ℕ) :
    A001519 (n + 1) = Nat.fib (2 * n + 1) ∧ A001519 (n + 2) = Nat.fib (2 * n + 3) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : A001519 (n + 1 + 2) = 3 * A001519 (n + 2) - A001519 (n + 1) := rfl
    rw [e, ih.1, ih.2]
    have h1 : Nat.fib (2 * (n + 1) + 3) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := by
      rw [show 2 * (n + 1) + 3 = (2 * n + 3) + 2 by ring, Nat.fib_add_two]
    have h2 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := by
      rw [show 2 * n + 4 = (2 * n + 2) + 2 by ring, Nat.fib_add_two]
    have h3 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * n + 3 = (2 * n + 1) + 2 by ring, Nat.fib_add_two]
    rw [h1, h2, h3]
    push_cast
    ring

theorem half (n : ℕ) : (n : ℤ) * (n + 1) / 2 * 2 = n * (n + 1) := by
  apply Int.ediv_mul_cancel
  rcases Int.even_or_odd (n : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (n + 1), by rw [hm]; ring⟩
  · exact ⟨n * (m + 1), by rw [hm]; ring⟩

theorem rec5 (m : ℕ) :
    (a (m + 5) : ℤ) = 6 * a (m + 4) - 13 * a (m + 3) + 13 * a (m + 2) - 6 * a (m + 1) + a m := by
  have e0 := closedA m
  have e1 := closedA (m + 1)
  have e2 := closedA (m + 2)
  have e3 := closedA (m + 3)
  have e4 := closedA (m + 4)
  have e5 := closedA (m + 5)
  simp only [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring,
    show 2 * (m + 2) + 1 = 2 * m + 1 + 2 + 2 by ring,
    show 2 * (m + 3) + 1 = 2 * m + 1 + 2 + 2 + 2 by ring,
    show 2 * (m + 4) + 1 = 2 * m + 1 + 2 + 2 + 2 + 2 by ring,
    show 2 * (m + 5) + 1 = 2 * m + 1 + 2 + 2 + 2 + 2 + 2 by ring, Nat.fib_add_two] at e1 e2 e3 e4 e5
  push_cast at e0 e1 e2 e3 e4 e5
  linarith

theorem cX (f : ℕ → ℤ) (c : ℤ) (n k : ℕ) :
    coeff n (PowerSeries.mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  split_ifs <;> simp

end OMAA317849Helpers

open PowerSeries OMA.S_oeis_a317849 OMAA317849Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a317849.main := by
  refine ⟨fun n _ => ?_, ?_⟩
  · have h1 := closedA n
    have h2 := (A001519_eq n).1
    have h3 := half n
    have h4 : A152948 (n + 2) = (n : ℤ) * (n + 1) / 2 + 2 := by
      rw [A152948, show ((n + 2 : ℕ) : ℤ) ^ 2 - 3 * ((n + 2 : ℕ) : ℤ) + 6 =
        (n : ℤ) * (n + 1) + 2 * 2 by push_cast; ring, Int.add_mul_ediv_right _ _ two_ne_zero]
    rw [h4, h2]
    constructor <;> linarith
  · have hD : ((X ^ 2 - 3 * X + 1) * (X - 1) ^ 3 : PowerSeries ℤ) = -(C 1 * X ^ 0)
        + C 6 * X ^ 1 - C 13 * X ^ 2 + C 13 * X ^ 3 - C 6 * X ^ 4 + C 1 * X ^ 5 := by
      simp only [map_one, map_ofNat]
      ring
    have hN : (-X * (1 - X + X ^ 2) : PowerSeries ℤ) =
        -(C 1 * X ^ 1) + C 1 * X ^ 2 - C 1 * X ^ 3 := by
      simp only [map_one]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, mul_sub, mul_neg, map_add, map_sub, map_neg, cX, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [a, Finset.sum_Icc_succ_top, Nat.fib_add_two, Nat.choose_two_right]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have hq := rec5 m
      simp only [↓reduceIte,
        show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega, show m + 5 ≠ 3 by omega,
        Nat.reduceLeDiff, Nat.reduceSubDiff]
      linarith
