import OMAStatements.S_mo_128670
import Mathlib

-- Problem: An expression with an alternating trilinear form, written in terms of the determinant
-- and a symmetric bilinear form (MathOverflow 128670)
-- Credit: @yhay81
--
-- Counterexample: F = ℚ, V = ℚ³, f = det (rows), σ = 0. For x = y = the standard basis,
-- f x * f y = 1, while c * det (σ (x i) (y j)) = c * det 0 = 0 for every c.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128670.main) := by
  intro h
  obtain ⟨c, hc⟩ := h ℚ (Fin 3 → ℚ) Matrix.detRowAlternating 0 (fun _ _ => rfl)
  have h1 := hc (1 : Matrix (Fin 3) (Fin 3) ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)
  have e : (Matrix.detRowAlternating : (Fin 3 → ℚ) [⋀^Fin 3]→ₗ[ℚ] ℚ)
      (1 : Matrix (Fin 3) (Fin 3) ℚ) = 1 := Matrix.det_one
  have h0 : (Matrix.of fun i j =>
      (0 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] ℚ) ((1 : Matrix (Fin 3) (Fin 3) ℚ) i)
        ((1 : Matrix (Fin 3) (Fin 3) ℚ) j)) = 0 := by
    ext i j
    rfl
  rw [e, h0, Matrix.det_zero, mul_zero, mul_one] at h1
  exact one_ne_zero h1
