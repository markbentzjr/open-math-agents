import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R3
import Mathlib
-- Shorter replacement: removes unused declarations (cop, fac2, prod3); the proof is otherwise unchanged.

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H2.R3.H1 | PR 94878 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB2k1052


theorem mod3 : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    rw [Nat.pow_mod]
    simp
  constructor
  · rintro ⟨hp, k, hk⟩
    have h1 : p ^ e % 3 = 2 := by
      rw [Nat.pow_mod, hp, hk, pow_succ, pow_mul]
      have := h4 k
      norm_num at this ⊢
      omega
    omega
  · rintro (hp | ⟨hp, k, hk⟩)
    · have h1 : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]
        simp
      omega
    · have h1 : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, hk, ← two_mul, pow_mul]
        have := h4 k
        norm_num at this ⊢
        exact this
      omega



end LB2k1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R3.H1 :=
  LB2k1052.mod3
