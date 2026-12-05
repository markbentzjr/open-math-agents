import OMAStatements.S_oeis_a006186
import Mathlib.Tactic

namespace OMA.P_oeis_a006186

open OMA.S_oeis_a006186

private lemma coeff_X_pow_mul_eq (m k : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.coeff k (PowerSeries.X ^ m * F) =
      if m ≤ k then PowerSeries.coeff (k - m) F else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hmk : m ≤ k
  · rw [if_pos hmk]
    rw [Finset.sum_eq_single (m, k - m)]
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ham : a ≠ m := fun h => hne (Prod.ext h (by omega))
      dsimp only
      rw [PowerSeries.coeff_X_pow, if_neg ham, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  · rw [if_neg hmk]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    have ham : a ≠ m := by omega
    dsimp only
    rw [PowerSeries.coeff_X_pow, if_neg ham, zero_mul]

private lemma coeff_den_mul (F : PowerSeries ℤ) (k : ℕ) :
    PowerSeries.coeff k (((PowerSeries.X - 1) * (PowerSeries.X ^ 2 - PowerSeries.X - 1)) * F) =
      PowerSeries.coeff k F
      - (if 2 ≤ k then 2 * PowerSeries.coeff (k - 2) F else 0)
      + (if 3 ≤ k then PowerSeries.coeff (k - 3) F else 0) := by
  have h1 : ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 - PowerSeries.X - 1)) * F =
      F - PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 2 * F) + PowerSeries.X ^ 3 * F := by
    simp only [map_ofNat]
    ring
  rw [h1, map_add, map_sub, PowerSeries.coeff_C_mul,
      coeff_X_pow_mul_eq 2 k F, coeff_X_pow_mul_eq 3 k F]
  split_ifs <;> ring

private lemma coeff_rhs (k : ℕ) :
    PowerSeries.coeff k ((1 : PowerSeries ℤ) + 5 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) =
      (if k = 0 then 1 else 0) + (if k = 1 then 5 else 0) +
      (if k = 2 then 6 else 0) + (if k = 3 then 1 else 0) := by
  have h5 : (5 : PowerSeries ℤ) * PowerSeries.X = PowerSeries.C (5 : ℤ) * PowerSeries.X ^ 1 := by
    simp
  have h6 : (6 : PowerSeries ℤ) * PowerSeries.X ^ 2 = PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 2 := by
    simp
  rw [h5, h6, map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

private lemma disprove_main :
    ¬ (((PowerSeries.X - 1) * (PowerSeries.X ^ 2 - PowerSeries.X - 1)) *
        PowerSeries.mk (fun n => (a006186 (n + 4) : ℤ)) =
        (1 : PowerSeries ℤ) + 5 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  intro h
  have hcoeff : ∀ k : ℕ,
      (a006186 (k + 4) : ℤ)
      - (if 2 ≤ k then 2 * (a006186 (k - 2 + 4) : ℤ) else 0)
      + (if 3 ≤ k then (a006186 (k - 3 + 4) : ℤ) else 0) =
      (if k = 0 then 1 else 0) + (if k = 1 then 5 else 0) +
      (if k = 2 then 6 else 0) + (if k = 3 then 1 else 0) := by
    intro k
    have hk := congrArg (PowerSeries.coeff k) h
    rw [coeff_den_mul, coeff_rhs] at hk
    simpa only [PowerSeries.coeff_mk] using hk
  have h0 := hcoeff 0
  have h1 := hcoeff 1
  have h2 := hcoeff 2
  have h3 := hcoeff 3
  have h4 := hcoeff 4
  have h5 := hcoeff 5
  have h6 := hcoeff 6
  have h7 := hcoeff 7
  have h8 := hcoeff 8
  have h9 := hcoeff 9
  have h10 := hcoeff 10
  have h11 := hcoeff 11
  have h12 := hcoeff 12
  have h13 := hcoeff 13
  have h14 := hcoeff 14
  have h15 := hcoeff 15
  have h16 := hcoeff 16
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have hnonneg : (0 : ℤ) ≤ (a006186 20 : ℤ) := Int.natCast_nonneg _
  omega

end OMA.P_oeis_a006186

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006186.main) :=
  OMA.P_oeis_a006186.disprove_main
