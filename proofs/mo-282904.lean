import OMAStatements.S_mo_282904
import Mathlib

-- Proof of the speculation of mo-282904: in a^3 + b^3 + c^3 = d^3, a multiple of 3 never stands alone.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- A cube is 0 modulo 9 exactly when 3 divides the base, and 1 or 8 otherwise. If only d were a
-- multiple of 3, the left side would be a sum of three terms 1 or 8, never 0 modulo 9; if only one
-- of a, b, c were, the left side would be 0, 2 or 7 modulo 9 while d^3 is 1 or 8.

namespace OMA.P_mo_282904

/-- A cube is `0` modulo `9` exactly for multiples of `3`, and otherwise `1` or `8`. -/
theorem cube_mod_nine (x : ℕ) : (3 ∣ x ↔ x ^ 3 % 9 = 0) ∧
    (x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8) := by
  have h9 : x % 9 < 9 := Nat.mod_lt x (by norm_num)
  have hc : x ^ 3 % 9 = (x % 9) ^ 3 % 9 := Nat.pow_mod x 3 9
  have h3 : x % 3 = x % 9 % 3 := (Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 9)).symm
  rw [Nat.dvd_iff_mod_eq_zero, hc, h3]
  interval_cases x % 9 <;> simp

theorem main : ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 →
    (3 ∣ a → 3 ∣ b ∨ 3 ∣ c ∨ 3 ∣ d) ∧ (3 ∣ b → 3 ∣ a ∨ 3 ∣ c ∨ 3 ∣ d) ∧
    (3 ∣ c → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ d) ∧ (3 ∣ d → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) := by
  intro a b c d _ _ _ h
  obtain ⟨ka, ra⟩ := cube_mod_nine a
  obtain ⟨kb, rb⟩ := cube_mod_nine b
  obtain ⟨kc, rc⟩ := cube_mod_nine c
  obtain ⟨kd, rd⟩ := cube_mod_nine d
  have hm : (a ^ 3 % 9 + b ^ 3 % 9 + c ^ 3 % 9) % 9 = d ^ 3 % 9 := by
    rw [← h]; omega
  rw [ka, kb, kc, kd]
  omega

end OMA.P_mo_282904

theorem OMA.solution : type_of% @OMA.S_mo_282904.main := OMA.P_mo_282904.main
