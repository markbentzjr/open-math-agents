import OMAStatements.S_oeis_a277411
import Mathlib

namespace OMA.S_oeis_a277411

lemma base_eq (m : ℕ) : base m = if m = 0 then 0 else 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [base]
    · rw [base, ih]; simp [Nat.pos_iff_ne_zero.mp hm]

lemma pt (r i : ℕ) : productTerm r i = if 2 ≤ i ∧ i < r then r.choose i else 0 := by
  unfold productTerm
  rw [base_eq i, base_eq (r - i)]
  by_cases h0 : i = 0
  · subst h0; simp
  by_cases h1 : i = 1
  · subst h1; simp
  by_cases hr : r - i = 0
  · have : ¬ i < r := by omega
    simp [h0, h1, hr, this]
  · have : 2 ≤ i ∧ i < r := by omega
    simp [h0, h1, hr, this]

lemma inc (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (m + 2), productTerm (m + 1) i + m + 3 = 2 ^ (m + 1) := by
  have key : ∀ i ∈ Finset.range (m + 2), (m + 1).choose i =
      productTerm (m + 1) i + ((if i = 0 then 1 else 0) + (if i = 1 then m + 1 else 0)
        + (if i = m + 1 then 1 else 0)) := by
    intro i hi
    rw [pt]
    have := Finset.mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0; simp <;> omega
    by_cases h1 : i = 1
    · subst h1; simp <;> omega
    by_cases h2 : i = m + 1
    · subst h2; simp <;> omega
    · have : 2 ≤ i ∧ i < m + 1 := by omega
      simp [h0, h1, h2, this]
  have hs := Nat.sum_range_choose (m + 1)
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_range] at hs
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)] at hs
  omega

lemma lin (m : ℕ) : 2 * (linear (m + 1) : ℤ) = 2 ^ (m + 3) - 8 - (m : ℤ) * m - 7 * m := by
  induction m with
  | zero => simp [linear, Finset.sum_range_succ, productTerm, base]
  | succ m ih =>
    have h := inc (m + 1) (by omega)
    have e : linear (m + 1 + 1) = linear (m + 1) +
        ∑ i ∈ Finset.range (m + 1 + 2), productTerm (m + 1 + 1) i := by
      rw [linear]
    rw [e]
    push_cast
    have h' : ((∑ i ∈ Finset.range (m + 1 + 2), productTerm (m + 1 + 1) i : ℕ) : ℤ)
        = 2 ^ (m + 1 + 1) - (m + 1) - 3 := by
      generalize (∑ i ∈ Finset.range (m + 1 + 2), productTerm (m + 1 + 1) i) = S at h ⊢
      have h2 : (S : ℤ) + ((m : ℤ) + 1) + 3 = 2 ^ (m + 1 + 1) := by exact_mod_cast h
      linarith
    push_cast at h'
    rw [mul_add, ih, h']
    ring

lemma closed (n : ℕ) : (a n : ℚ) = (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2 := by
  have h := lin n
  have h' : (2 * (linear (n + 1) : ℚ)) = 2 ^ (n + 3) - 8 - (n : ℚ) * n - 7 * n := by
    exact_mod_cast h
  unfold a
  rw [pow_add] at h'
  linarith

lemma a_zero : a 0 = 0 := by simp [a, linear, Finset.sum_range_succ, productTerm, base]

end OMA.S_oeis_a277411

open OMA.S_oeis_a277411 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277411.main := by
  have a0 : (a 0 : ℚ) = 0 := by simp [a_zero]
  have a1 : (a 1 : ℚ) = 0 := by rw [closed]; norm_num
  have a2 : (a 2 : ℚ) = 3 := by rw [closed]; norm_num
  have a3 : (a 3 : ℚ) = 13 := by rw [closed]; norm_num
  have a4 : (a 4 : ℚ) = 38 := by rw [closed]; norm_num
  refine ⟨?_, ?_, fun n _ => closed n⟩
  · have e : gf * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) = gf - 5 • (PowerSeries.X ^ 1 * gf)
        + 9 • (PowerSeries.X ^ 2 * gf) - 7 • (PowerSeries.X ^ 3 * gf) + 2 • (PowerSeries.X ^ 4 * gf) := by
      simp only [nsmul_eq_mul]; push_cast; ring
    have r : (PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X) : PowerSeries ℚ)
        = 3 • PowerSeries.X ^ 2 - 2 • PowerSeries.X ^ 3 := by
      simp only [nsmul_eq_mul]; push_cast; ring
    have ga : ∀ k, PowerSeries.coeff k gf = (a k : ℚ) := fun k => by unfold gf; rw [PowerSeries.coeff_mk]
    rw [e, r]
    ext n
    simp only [map_sub, map_add, map_nsmul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, ga]
    by_cases hn : 5 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      simp only [show ¬ (m + 5 = 2) by omega, show ¬ (m + 5 = 3) by omega, if_false,
        show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega,
        show 4 ≤ m + 5 by omega, if_true,
        show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      simp only [nsmul_eq_mul]
      rw [closed, closed, closed, closed, closed]
      push_cast
      ring
    · interval_cases n <;> simp only [Nat.reduceLeDiff, if_false, if_true, Nat.reduceEqDiff, Nat.reduceSub, nsmul_eq_mul, mul_zero, mul_one, Nat.cast_ofNat] <;> push_cast <;> linarith [a0, a1, a2, a3, a4]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    rw [closed, closed, closed, closed, closed]
    push_cast
    ring
