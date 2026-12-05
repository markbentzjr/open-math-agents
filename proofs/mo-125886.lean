import OMAStatements.S_mo_125886
import Mathlib

open OMA.S_mo_125886

namespace Proof_mo_125886

theorem main : ∀ (n : ℕ) (u v : Fin (n + 1) → ℤ),
    (∀ i, 0 < u i ∧ 0 < v i) →
    (∀ i (x : ℝ), ∃ y : ℝ, quad (u i) (v i) x y = 0) ∧
    ¬ ∃ x : Fin (n + 1) → ℝ, ∀ i, quad (u i) (v i) (x i) (x (i + 1)) = 0 := by
  intro n u v h
  constructor
  · intro i x
    refine ⟨x + (u i : ℝ), ?_⟩
    simp only [quad, Int.cast_add, Int.cast_mul]
    ring
  · rintro ⟨x, hx⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hle := hi (i + 1) (Finset.mem_univ _)
    have eqn := hx i
    simp only [quad, Int.cast_add, Int.cast_mul] at eqn
    have hz : (x (i+1) - x i - u i) * (x (i+1) - x i - v i) = 0 := by
      linarith only [eqn]
    have hu : (0 : ℝ) < u i := by exact_mod_cast (h i).1
    have hv : (0 : ℝ) < v i := by exact_mod_cast (h i).2
    rcases mul_eq_zero.mp hz with h | h <;> linarith

end Proof_mo_125886

theorem OMA.solution : type_of% @OMA.S_mo_125886.main := Proof_mo_125886.main
