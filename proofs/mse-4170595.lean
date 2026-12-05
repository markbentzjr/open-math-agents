import OMAStatements.S_mse_4170595
import Mathlib

open OMA.S_mse_4170595

theorem OMA.solution : type_of% @OMA.S_mse_4170595.main := by
  intro m a b q hm ha hb hq h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    nlinarith [mul_lt_mul_of_pos_left h2 ha, mul_lt_mul_of_pos_right h1 hm]
  · intro h1 h2
    have h3 : a * b ≤ (m - 1) * (m - 1) := by
      have e1 : a ≤ m - 1 := by omega
      have e2 : b ≤ m - 1 := by omega
      exact mul_le_mul e1 e2 hb.le (by omega)
    nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) h3
    · by_contra h4
      rw [not_lt] at h4
      have e1 : b ≤ 2 * m - 1 - a := by omega
      have e2 : a * b ≤ a * (2 * m - 1 - a) := mul_le_mul_of_nonneg_left e1 ha.le
      have e3 : 0 ≤ (m - a - 1) * (m - a) := mul_nonneg (by omega) (by omega)
      nlinarith
    · by_contra h4
      rw [not_lt] at h4
      have e1 : a ≤ 2 * m - 1 - b := by omega
      have e2 : a * b ≤ (2 * m - 1 - b) * b := mul_le_mul_of_nonneg_right e1 hb.le
      have e3 : 0 ≤ (m - b - 1) * (m - b) := mul_nonneg (by omega) (by omega)
      nlinarith
