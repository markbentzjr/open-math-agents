import OMAStatements.S_mo_362873
import Mathlib

-- Problem mo-362873: n = a^3 + b^3 + c^3 - 3abc has an integer solution iff n is not 3 or 6 mod 9.
-- Upstream: statements/mo-362873.lean (declaration OMA.S_mo_362873.main)
--
-- Sufficiency by explicit witnesses: (k, k, k+1) gives 3k+1, (k, k+1, k+1) gives 3k+2,
-- (k-1, k, k+1) gives 9k. Necessity: modulo 9 the form never takes the values 3 or 6
-- (a finite check over (ZMod 9)^3).

private theorem form_mod9 :
    ∀ a b c : ZMod 9, a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 3 ∧
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 6 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_362873.main := by
  intro n
  constructor
  · rintro ⟨a, b, c, rfl⟩
    set X : ℤ := a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c with hX
    have hcast : (X : ZMod 9) =
        (a : ZMod 9) ^ 3 + (b : ZMod 9) ^ 3 + (c : ZMod 9) ^ 3
          - 3 * (a : ZMod 9) * (b : ZMod 9) * (c : ZMod 9) := by rw [hX]; push_cast; ring
    have hmod : ((X % 9 : ℤ) : ZMod 9) = (X : ZMod 9) := by
      exact_mod_cast ZMod.intCast_mod X 9
    obtain ⟨h3, h6⟩ := form_mod9 a b c
    constructor
    · intro h
      rw [h] at hmod
      apply h3
      rw [← hcast, ← hmod]
      rfl
    · intro h
      rw [h] at hmod
      apply h6
      rw [← hcast, ← hmod]
      rfl
  · rintro ⟨h3, h6⟩
    have : n % 3 = 1 ∨ n % 3 = 2 ∨ n % 9 = 0 := by omega
    rcases this with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
      exact ⟨k, k, k + 1, by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      exact ⟨k, k + 1, k + 1, by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 9 * k := ⟨n / 9, by omega⟩
      exact ⟨k - 1, k, k + 1, by ring⟩
