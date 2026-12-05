import OMAStatements.S_oeis_a118109

/- OEIS A118109. Colin Barker conjectured the recurrence and generating function.
Karl V. Keller, Jr. conjectured the floor formula. The Lean statement is from
snoozingnewt, project PR 807. Michael De Vlieger illustrated the four-p2
blocks in the OEIS entry.
At even times the light cone consists of isolated ones every four cells.
At odd times the repeating block is 1110, truncated at the light cone. -/


open OMA.S_oeis_a118109 Finset

private theorem p1 (l c r : Bool) :
    ruleOut 54 l c r = true ↔
      (c = true ∧ l ≠ true ∧ r ≠ true) ∨ (c ≠ true ∧ (l = true ∨ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

private theorem row (t : ℕ) (i : ℤ) :
    cell 54 t i = true ↔
      -(t : ℤ) ≤ i ∧ i ≤ (t : ℤ) ∧
      ((t % 2 = 0 ∧ (i + t) % 4 = 0) ∨ (t % 2 = 1 ∧ (i + t) % 4 ≠ 3)) := by
  induction t generalizing i with
  | zero =>
    simp [cell]
    omega
  | succ t ih =>
    simp only [cell, p1, ne_eq, ih, Nat.cast_succ]
    have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have hi : (i + (t : ℤ)) % 4 = 0 ∨ (i + t) % 4 = 1 ∨ (i + t) % 4 = 2 ∨ (i + t) % 4 = 3 := by omega
    rcases ht with ht | ht <;> rcases hi with hi | hi | hi | hi <;> omega

private def p2 (n j : ℕ) : Prop :=
  (n % 2 = 0 ∧ j % 4 = 0) ∨ (n % 2 = 1 ∧ j % 4 ≠ 3)

private instance (n j : ℕ) : Decidable (p2 n j) := by
  unfold p2
  infer_instance

private theorem p3 (n : ℕ) :
    a n = ∑ j ∈ range (2 * n + 1), if p2 n j then (10 : ℤ) ^ (2 * n - j) else 0 := by
  unfold a
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have iffDigit : cell 54 n ((j : ℤ) - n) = true ↔ p2 n j := by
    rw [row]
    unfold p2
    omega
  simp only [iffDigit]

private def p4 (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 111

/-- Advancing two rows appends 0001 at even times and 0111 at odd times. -/
private theorem p5 (n : ℕ) : a (n + 2) = 10000 * a n + p4 n := by
  rw [p3, p3]
  have len : 2 * (n + 2) + 1 = (2 * n + 1) + 4 := by omega
  rw [len, sum_range_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have exp : 2 * (n + 2) - j = (2 * n - j) + 4 := by omega
    have eqd : p2 (n + 2) j ↔ p2 n j := by
      unfold p2
      omega
    rw [exp, pow_add]
    simp only [eqd]
    split <;> ring
  · simp only [sum_range_succ, sum_range_zero, zero_add]
    rw [show 2 * (n + 2) - (2 * n + 1 + 0) = 3 by omega,
        show 2 * (n + 2) - (2 * n + 1 + 1) = 2 by omega,
        show 2 * (n + 2) - (2 * n + 1 + 2) = 1 by omega,
        show 2 * (n + 2) - (2 * n + 1 + 3) = 0 by omega]
    unfold p2 p4
    split_ifs <;> omega

private theorem p6 (n : ℕ) : p4 (n + 2) = p4 n := by
  unfold p4
  simp

private theorem p7 (n : ℕ) : a (n + 4) = 10001 * a (n + 2) - 10000 * a n := by
  have h := p5 (n + 2)
  rw [p6] at h
  linarith [p5 n]

private theorem p8 : a 0 = 1 := by decide
private theorem p9 : a 1 = 111 := by decide

/-- The p4 is also the remainder in the division by 9999. -/
private theorem p10 (n : ℕ) :
    9999 * a n + p4 n = (10000 + 1100 * ((n : ℤ) % 2)) * 100 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [p8]
    decide
  | one =>
    rw [p9]
    decide
  | more n ih _ =>
    rw [p5, p6, pow_add]
    have hm : ((n + 2 : ℕ) : ℤ) % 2 = (n : ℤ) % 2 := by omega
    rw [hm]
    nlinarith only [ih]

private theorem p11 (n : ℕ) :
    (a n : ℚ) = ((⌊((10000 + 1100 * (((n : ℤ) % 2 : ℤ) : ℚ)) * (100 : ℚ) ^ (n : ℤ) / 9999 : ℚ)⌋ : ℤ) : ℚ) := by
  have hq := congrArg (fun x : ℤ => (x : ℚ)) (p10 n)
  push_cast at hq
  rw [zpow_natCast]
  have hb : 0 ≤ (p4 n : ℚ) ∧ (p4 n : ℚ) < 9999 := by
    unfold p4
    split <;> norm_num
  have hh : ⌊((10000 + 1100 * (((n : ℤ) % 2 : ℤ) : ℚ)) * (100 : ℚ) ^ n / 9999 : ℚ)⌋ = a n := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  rw [hh]

open PowerSeries

private theorem p12 :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) = 1 + 111 * X := by
  let F := PowerSeries.mk (fun n => (a n : ℚ))
  change F * _ = _
  have poly : F * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) = F - (10001 : ℕ) • (F * X ^ 2) + (10000 : ℕ) • (F * X ^ 4) := by
    simp only [nsmul_eq_mul]
    ring
  rw [poly, show (111 : ℚ⟦X⟧) * X = (111 : ℕ) • X by simp [nsmul_eq_mul]]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_one, coeff_X, coeff_mul_X_pow', F, coeff_mk]
  simp only [nsmul_eq_mul]
  have a2 := p5 0
  have a3 := p5 1
  rw [p8] at a2
  rw [p9] at a3
  norm_num [p4] at a2 a3
  by_cases h : n < 4
  · interval_cases n <;> norm_num [p8, p9, a2, a3]
  · have hr := p7 (n - 4)
    rw [show n - 4 + 4 = n by omega, show n - 4 + 2 = n - 2 by omega] at hr
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega), mul_zero, add_zero]
    exact_mod_cast (by linarith [hr] : a n - 10001 * a (n - 2) + 10000 * a (n - 4) = 0)


theorem OMA.solution : type_of% @OMA.S_oeis_a118109.main := by
  refine ⟨?_, p12, p11⟩
  intro n hn
  have h := p7 (n - 4)
  rwa [show n - 4 + 4 = n by omega, show n - 4 + 2 = n - 2 by omega] at h
