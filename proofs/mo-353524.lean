import OMAStatements.S_mo_353524
import Mathlib

-- Problem: golden ratio case of MathOverflow 353524.
-- Proof (Lucia's comment): with θ = n φ - m ∈ (0, 1) and φ² = φ + 1,
-- m φ = m + n - θ (φ - 1), and 0 < θ (φ - 1) < 1, so ⌊m φ⌋ = m + n - 1, which is odd.

theorem OMA.solution : type_of% @OMA.S_mo_353524.main := by
  intro n hn hm
  set m := ⌊(n : ℝ) * Real.goldenRatio⌋₊ with hmdef
  obtain ⟨j, hj⟩ := hn
  have hn0 : n ≠ 0 := by omega
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hpos : 0 ≤ (n : ℝ) * Real.goldenRatio := by positivity
  have h1 : (m : ℝ) ≤ n * Real.goldenRatio := Nat.floor_le hpos
  have h2 : (n : ℝ) * Real.goldenRatio < m + 1 := Nat.lt_floor_add_one _
  have hne : (n : ℝ) * Real.goldenRatio ≠ m :=
    Irrational.ne_nat (Real.goldenRatio_irrational.natCast_mul hn0) m
  have h1' : (m : ℝ) < n * Real.goldenRatio := lt_of_le_of_ne h1 (Ne.symm hne)
  have key : (m : ℝ) * Real.goldenRatio
      = m + n - ((n : ℝ) * Real.goldenRatio - m) * (Real.goldenRatio - 1) := by
    linear_combination (n : ℝ) * Real.goldenRatio_sq
  have hfl : ⌊(m : ℝ) * Real.goldenRatio⌋₊ = m + 2 * j := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hnj : (n : ℝ) = 2 * j + 1 := by exact_mod_cast hj
    have ha : 0 < ((n : ℝ) * Real.goldenRatio - m) * (Real.goldenRatio - 1) :=
      mul_pos (by linarith) (by linarith)
    have hb : ((n : ℝ) * Real.goldenRatio - m) * (Real.goldenRatio - 1) < 1 := by
      have : ((n : ℝ) * Real.goldenRatio - m) * (Real.goldenRatio - 1)
          < 1 * 1 := by
        apply mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    push_cast
    constructor <;> nlinarith
  rw [hfl]
  exact hm.add_even (even_two_mul j)
