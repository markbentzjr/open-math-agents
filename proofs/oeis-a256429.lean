import OMAStatements.S_oeis_a256429

open OMA.S_oeis_a256429 PowerSeries

private def balance₁ (x : St) : ℚ := -20*x.rs + 25*x.w2 + 15*x.w3 + 25*x.w4
private def balance₂ (x : St) : ℚ :=
  40*x.b - 20*x.rs + 40*x.w1 + 15*x.w2 + 25*x.w3 + 15*x.w4

private theorem balances (k : ℕ) : balance₁ (st k) = 0 ∧ balance₂ (st k) = 0 := by
  induction k with
  | zero => norm_num [st, init, balance₁, balance₂]
  | succ k ih =>
    have h₁ : balance₁ (step (st k)) = balance₂ (st k) := by
      simp only [balance₁, balance₂, step]
      ring
    have h₂ : balance₂ (step (st k)) = balance₁ (st k) := by
      simp only [balance₁, balance₂, step]
      ring
    exact ⟨h₁.trans ih.2, h₂.trans ih.1⟩

private theorem four_steps (x : St) :
    (step (step (step (step x)))).s -
      3*(step (step (step x))).s + 4*(step (step x)).s - 7*(step x).s + 5*x.s =
      balance₁ x := by
  simp only [step, balance₁]
  ring

private theorem recurrence (n : ℕ) (hn : 3 < n) :
    a n = 3 * a (n - 1) - 4 * a (n - 2) + 7 * a (n - 3) - 5 * a (n - 4) := by
  by_cases h : 8 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have ha (m : ℕ) (hm : 4 ≤ m) : a m = (st (m - 4)).s := by
      unfold a
      split_ifs <;> first | rfl | omega
    rw [ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega)]
    rw [show 8 + k - 4 = k+4 by omega, show 8+k-1-4 = k+3 by omega,
      show 8+k-2-4 = k+2 by omega, show 8+k-3-4 = k+1 by omega,
      show k+4-4 = k by omega]
    have eq := (four_steps (st k)).trans (balances k).1
    change (st (k+4)).s - 3*(st (k+3)).s + 4*(st (k+2)).s -
      7*(st (k+1)).s + 5*(st k).s = 0 at eq
    linarith
  · interval_cases n <;> norm_num [a, st, init, step]

theorem OMA.solution : type_of% @OMA.S_oeis_a256429.main := by
  refine ⟨recurrence, ?_⟩
  rw [show ((X : PowerSeries ℚ) - 1) * (5*X^3 - 2*X^2 + 2*X - 1) =
      1 - C (3 : ℚ)*X^1 + C (4 : ℚ)*X^2 - C (7 : ℚ)*X^3 + C (5 : ℚ)*X^4 by simp only [map_ofNat]; ring]
  rw [show -(3*(X : PowerSeries ℚ)^2 - 3*X - 1) =
      1 + C (3 : ℚ)*X^1 - C (3 : ℚ)*X^2 by simp only [map_ofNat]; ring]
  simp only [mul_add, mul_sub, mul_one, mul_left_comm (mk a)]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_C, coeff_one, coeff_mul_X_pow', coeff_mk]
  by_cases h : 3 < n
  · simp (disch := omega) only [if_pos, if_neg, add_zero, sub_zero]
    linarith [recurrence n h]
  · interval_cases n <;> norm_num [a, st, init, step]