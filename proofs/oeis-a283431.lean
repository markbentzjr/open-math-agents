import OMAStatements.S_oeis_a283431
import Mathlib

/-!
Disproof of the conjecture a(n) = A257564(n+2) of A283431, at n = 5.
A257564(7) = 1, but H(5,x) = 32x^5 - 160x^3 + 120x has two different zeros in (-1, 1):
0 and sqrt((5 - sqrt 10)/2). A set with two different elements does not have exactly one element.
-/

namespace OMA.P_oeis_a283431

open Polynomial OMA.S_oeis_a283431

theorem evalH5 (x : ℝ) : (H 5).eval x = 32 * x ^ 5 - 160 * x ^ 3 + 120 * x := by
  simp only [H, eval_sub, eval_mul, eval_add, eval_X, eval_one, eval_ofNat, eval_natCast]
  push_cast
  ring

theorem b7 : A257564 (5 + 2) = 1 := by
  have h : Nat.sqrt 7 = 2 := (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm
  simp [A257564, r, h]

end OMA.P_oeis_a283431

open Polynomial OMA.S_oeis_a283431 OMA.P_oeis_a283431 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283431.main) := by
  intro hmain
  have h5 := hmain 5
  rw [b7] at h5
  unfold a at h5
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h5
  have hs0 : (0 : ℝ) ≤ 10 := by norm_num
  have hs2 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt hs0
  have hs3 : 3 < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs4 : Real.sqrt 10 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht0 : 0 < (5 - Real.sqrt 10) / 2 := by linarith
  have ht2 : Real.sqrt ((5 - Real.sqrt 10) / 2) ^ 2 = (5 - Real.sqrt 10) / 2 := Real.sq_sqrt ht0.le
  have hr0 : 0 < Real.sqrt ((5 - Real.sqrt 10) / 2) := Real.sqrt_pos.mpr ht0
  have hr1 : Real.sqrt ((5 - Real.sqrt 10) / 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have m0 : (0 : ℝ) ∈ {x : ℝ | -1 < x ∧ x < 1 ∧ (H 5).eval x = 0} := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [evalH5]; ring
  have m1 : Real.sqrt ((5 - Real.sqrt 10) / 2) ∈ {x : ℝ | -1 < x ∧ x < 1 ∧ (H 5).eval x = 0} := by
    refine ⟨by linarith, hr1, ?_⟩
    rw [evalH5]
    generalize Real.sqrt ((5 - Real.sqrt 10) / 2) = t at ht2
    have : 32 * t ^ 5 - 160 * t ^ 3 + 120 * t = 8 * t * (4 * (t ^ 2) ^ 2 - 20 * t ^ 2 + 15) := by ring
    rw [this, ht2]
    have : 4 * ((5 - Real.sqrt 10) / 2) ^ 2 - 20 * ((5 - Real.sqrt 10) / 2) + 15
        = Real.sqrt 10 ^ 2 - 10 := by ring
    rw [this, hs2]; ring
  rw [hc] at m0 m1
  have e0 : (0 : ℝ) = c := m0
  have e1 : Real.sqrt ((5 - Real.sqrt 10) / 2) = c := m1
  linarith
