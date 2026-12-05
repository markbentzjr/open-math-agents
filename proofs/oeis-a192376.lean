import OMAStatements.S_oeis_a192376
import Mathlib

-- Proof of Colin Barker's conjecture in OEIS A192376 (statement by @ivillar).
-- Idea: modulo N = x^2 - x - 2 we have x^2 - x - 1 = N + 1, so the reduction c(n) + d(n)*x of p(n,x)
-- satisfies c(n+2) = 4d(n+1) - c(n), d(n+2) = 2c(n+1) + 2d(n+1) - d(n); eliminating d gives the
-- order-4 recurrence for c, and the g.f. follows.

private noncomputable abbrev Xs {R : Type*} [Semiring R] : PowerSeries R := PowerSeries.X

namespace OMAA192376Helpers

open Polynomial OMA.S_oeis_a192376

def cd : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | n + 2 => (4 * (cd (n + 1)).2 - (cd n).1, 2 * (cd (n + 1)).1 + 2 * (cd (n + 1)).2 - (cd n).2)

theorem hM : (X ^ 2 - X - 2 : ℤ[X]).Monic := by monicity!

private noncomputable def linearPart (n : ℕ) : ℤ[X] := C (cd n).2 * X + C (cd n).1

theorem dvd_step : ∀ n : ℕ, (X ^ 2 - X - 2 : ℤ[X]) ∣ p n - linearPart n
  | 0 => by simp [linearPart, p, cd]
  | 1 => by simp [linearPart, p, cd]
  | n + 2 => by
    have h1 := dvd_step (n + 1)
    have h0 := dvd_step n
    have e : p (n + 2) - linearPart (n + 2) =
        2 * X * (p (n + 1) - linearPart (n + 1)) -
          (p n - linearPart n) +
          (X ^ 2 - X - 2) * (C (2 * (cd (n + 1)).2) - p n) := by
      simp only [linearPart, p, cd, map_add, map_sub, map_mul, map_ofNat]
      ring
    rw [e]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h1 _) h0) (dvd_mul_right _ _)

theorem reduce_eq (n : ℕ) : reduce (p n) = C (cd n).2 * X + C (cd n).1 := by
  unfold reduce
  change _ = linearPart n
  rw [modByMonic_eq_of_dvd_sub hM (dvd_step n), (modByMonic_eq_self_iff hM).mpr]
  have h2 : (X ^ 2 - X - 2 : ℤ[X]).degree = 2 := by compute_degree!
  rw [h2]
  exact degree_linear_lt

theorem a_eq (n : ℕ) : a n = (cd n).1 := by
  unfold a
  rw [reduce_eq, coeff_add, coeff_C_mul, coeff_X_zero, coeff_C]
  simp

theorem rc (n : ℕ) : (cd (n + 2)).1 = 4 * (cd (n + 1)).2 - (cd n).1 := by simp [cd]
theorem rd (n : ℕ) : (cd (n + 2)).2 = 2 * (cd (n + 1)).1 + 2 * (cd (n + 1)).2 - (cd n).2 := by
  simp [cd]

theorem c_rec (n : ℕ) : (cd (n + 4)).1 = 2 * (cd (n + 3)).1 + 6 * (cd (n + 2)).1 +
    2 * (cd (n + 1)).1 - (cd n).1 := by
  linear_combination rc (n+2) + 4 * rd (n+1) - 2 * rc (n+1) + rc n

theorem key : PowerSeries.mk (fun n => ((cd n).1 : ℚ)) *
    ((Xs + 1) ^ 2 * (Xs ^ 2 - 4 * Xs + 1)) =
    Xs * (Xs - 1) ^ 2 := by
  set F := PowerSeries.mk (fun n => ((cd n).1 : ℚ))
  have e1 : F * ((Xs + 1) ^ 2 * (Xs ^ 2 - 4 * Xs + 1)) =
      F - PowerSeries.C (2 : ℚ) * (Xs ^ 1 * F) -
        PowerSeries.C (6 : ℚ) * (Xs ^ 2 * F) -
        PowerSeries.C (2 : ℚ) * (Xs ^ 3 * F) + Xs ^ 4 * F := by
    simp only [map_ofNat]
    ring
  have e2 : (Xs * (Xs - 1) ^ 2 : PowerSeries ℚ) =
      Xs ^ 1 - PowerSeries.C (2 : ℚ) * Xs ^ 2 + Xs ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [F, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hn : n ≤ 3
  · interval_cases n <;> norm_num [cd]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    have q := congrArg (Int.cast : ℤ → ℚ) (c_rec j)
    push_cast at q
    simp
    linear_combination q

end OMAA192376Helpers

open Polynomial OMA.S_oeis_a192376 OMAA192376Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a192376.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
    rw [show j + 5 - 1 = j + 1 + 3 by omega, show j + 5 - 2 = j + 1 + 2 by omega,
      show j + 5 - 3 = j + 1 + 1 by omega, show j + 5 - 4 = j + 1 by omega,
      show j + 5 = j + 1 + 4 by omega, a_eq, a_eq, a_eq, a_eq, a_eq]
    exact c_rec (j + 1)
  · have hX : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) =
        PowerSeries.mk (fun n => ((cd n).1 : ℚ)) := by
      ext n
      rcases n with _ | n
      · simp [cd]
      · simp [a_eq]
    rw [hX, G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp), key]
