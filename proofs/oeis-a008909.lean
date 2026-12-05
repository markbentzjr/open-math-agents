import OMAStatements.S_oeis_a008909
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a008909.main := by
  intro G A hcf hA
  obtain ⟨hG0, D1, D2, D3, D4, hd4, hd3, hd2, hd1, h4, h3, h2, h1, hg⟩ := hcf
  have hx : (X * (1 - X) : PowerSeries ℚ) * (A^2*X^3 - 2*A^2*X^2 + A^2*X - 2*A*X^4 + 3*A*X^3 - 3*A*X^2 + 3*A*X - A + X^5 - X^4 + 2*X^3 - 2*X^2 + X) = 0 := by
    linear_combination (-D1*D2*D3*G*X^2 + D1*D2*D3*X^2 + D1*D2*G*X^2 - D1*D2*X^2 + D1*D3*G*X^2 - D1*D3*X^2 - D1*G*X^2 + D1*X^2 + D2*D3*G*X^2 - D2*D3*X^2 - D2*G*X^2 + D2*X^2 - D3*G*X^2 + D3*X^2 + G*X^2 - X^2) * h4 + (D1*D2*G^2*X^3 - D1*D2*G*X^3 - D1*D2*G*X^2 + D1*D2*X^2 - D1*G^2*X^3 + D1*G*X^3 + D1*G*X^2 - D1*X^2 - D2*G^2*X^3 + D2*G*X^3 + D2*G*X^2 - D2*X^2 + G^2*X^3 - G*X^3 - G*X^2 + X^2) * h3 + (D1*G*X^2 - D1*X^2 - G*X^2 + X^2) * h2 + (-G^2*X^4 + G*X^4 + G*X^3 - G*X^2 - X^3 + X^2) * h1 + (-G*X^4 + 2*X^3 - X^2) * hg + (A*X^4 - 2*A*X^3 + A*X^2 + G*X^4 - G*X^3 - X^5 + X^4 - 2*X^3 + 3*X^2 - X) * hA
  have hne : (X * (1 - X) : PowerSeries ℚ) ≠ 0 := by
    refine mul_ne_zero PowerSeries.X_ne_zero ?_
    intro h0
    have h1 := congrArg PowerSeries.constantCoeff h0
    simp at h1
  have hQ := (mul_eq_zero.1 hx).resolve_left hne
  have c2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  have c4 : (C (4 : ℚ) : PowerSeries ℚ) = 4 := map_ofNat C 4
  rw [c2, c4]
  linear_combination (4 * X) * hQ
