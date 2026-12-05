import OMAStatements.S_mo_278005
import Mathlib

open OMA.S_mo_278005

namespace OMA.S_mo_278005.Aux

lemma facts (N : ℕ) (h : ℚ) (hh : (N : ℚ) * |h| < 1) (k : ℕ) (hk : k < N) :
    1 - h * (k : ℚ) ≠ 0 ∧ 1 + h * (k : ℚ) ≠ 0 ∧ 1 - h ^ 2 * (k : ℚ) ^ 2 ≠ 0 := by
  have hk' : (k : ℚ) < N := by exact_mod_cast hk
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hlt : (k : ℚ) * |h| < 1 := by
    calc (k : ℚ) * |h| ≤ (N : ℚ) * |h| := by gcongr
      _ < 1 := hh
  have e1 : |(k : ℚ) * h| < 1 := by rw [abs_mul, abs_of_nonneg hk0]; exact hlt
  rw [abs_lt] at e1
  rw [mul_comm h (k : ℚ)]
  have e2 : h ^ 2 * (k : ℚ) ^ 2 = ((k : ℚ) * h) ^ 2 := by ring
  rw [e2]
  refine ⟨?_, ?_, ?_⟩
  · intro e; linarith [e1.2]
  · intro e; linarith [e1.1]
  · intro e
    have : ((k : ℚ) * h) ^ 2 = 1 := by linarith
    have h3 : |(k : ℚ) * h| ^ 2 = 1 := by rw [sq_abs]; exact this
    nlinarith [abs_nonneg ((k : ℚ) * h), abs_lt.mpr e1]

end OMA.S_mo_278005.Aux

open OMA.S_mo_278005.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_278005.main := by
  intro d hd h hh
  have hd' : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by simpa using hd
  rcases hd' with rfl | rfl | rfl | rfl
  · have f1 := facts 2 h hh 1 (by norm_num)
    norm_num at f1
    obtain ⟨a1, b1, c1⟩ := f1
    simp only [hookSum, rhs, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, Finset.Icc_self, Finset.prod_singleton]
    norm_num [Nat.factorial]
    field_simp
    ring
  · have f1 := facts 3 h hh 1 (by norm_num)
    have f2 := facts 3 h hh 2 (by norm_num)
    norm_num at f1 f2
    obtain ⟨a1, b1, c1⟩ := f1
    obtain ⟨a2, b2, c2⟩ := f2
    simp only [hookSum, rhs, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, Finset.Icc_self, Finset.prod_singleton]
    norm_num [Nat.factorial, Finset.Icc, LocallyFiniteOrder.finsetIcc, List.range']
    field_simp
    ring
  · have f1 := facts 4 h hh 1 (by norm_num)
    have f2 := facts 4 h hh 2 (by norm_num)
    have f3 := facts 4 h hh 3 (by norm_num)
    norm_num at f1 f2 f3
    obtain ⟨a1, b1, c1⟩ := f1
    obtain ⟨a2, b2, c2⟩ := f2
    obtain ⟨a3, b3, c3⟩ := f3
    simp only [hookSum, rhs, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, Finset.Icc_self, Finset.prod_singleton]
    norm_num [Nat.factorial, Finset.Icc, LocallyFiniteOrder.finsetIcc, List.range']
    field_simp
    ring
  · have f1 := facts 5 h hh 1 (by norm_num)
    have f2 := facts 5 h hh 2 (by norm_num)
    have f3 := facts 5 h hh 3 (by norm_num)
    have f4 := facts 5 h hh 4 (by norm_num)
    norm_num at f1 f2 f3 f4
    obtain ⟨a1, b1, c1⟩ := f1
    obtain ⟨a2, b2, c2⟩ := f2
    obtain ⟨a3, b3, c3⟩ := f3
    obtain ⟨a4, b4, c4⟩ := f4
    simp only [hookSum, rhs, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, Finset.Icc_self, Finset.prod_singleton]
    norm_num [Nat.factorial, Finset.Icc, LocallyFiniteOrder.finsetIcc, List.range']
    field_simp
    ring
