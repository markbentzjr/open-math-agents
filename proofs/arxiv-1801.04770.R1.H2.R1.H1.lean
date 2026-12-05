import OMAReductions.R_arxiv_1801_04770_R1_H2_R1
import Mathlib

/-! Modulo `4`: an even base gives `a^n ≡ 0` (`n ≥ 2`), an odd base gives `b^n ∈ {1, 3}`; the product
`(0 - 2)(b^n - 2)` is `2 (mod 4)`, and squares are `0, 1 (mod 4)`. -/

lemma OMA.A1801.even_pow (a n : ℕ) (ha : a % 2 = 0) (hn : 2 ≤ n) : ((a : ZMod 4)) ^ n = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  push_cast
  rw [pow_add]
  have : ∀ C : ZMod 4, (2 * C) ^ 2 = 0 := by decide
  rw [this, mul_zero]

lemma OMA.A1801.odd_pow (b n : ℕ) (hb : b % 2 = 1) :
    ((b : ZMod 4)) ^ n = 1 ∨ ((b : ZMod 4)) ^ n = 3 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d + 1 := ⟨b / 2, by omega⟩
  push_cast
  have hsq : ∀ D : ZMod 4, (2 * D + 1) ^ 2 = 1 := by decide
  rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hsq, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
  · simp
  · rw [pow_one]
    generalize (d : ZMod 4) = D
    revert D
    decide

theorem OMA.solution : OMA.R_arxiv_1801_04770_R1_H2_R1.H1 := by
  intro a b n x _ _ hn _ hab h
  have hz := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at hz
  generalize (x : ZMod 4) = X at hz
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [OMA.A1801.even_pow a n ha (by omega)] at hz
    rcases OMA.A1801.odd_pow b n (by omega) with e | e <;> rw [e] at hz <;> revert X hz <;> decide
  · rw [OMA.A1801.even_pow b n (by omega) (by omega)] at hz
    rcases OMA.A1801.odd_pow a n ha with e | e <;> rw [e] at hz <;> revert X hz <;> decide
