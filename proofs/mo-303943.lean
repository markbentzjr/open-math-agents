import OMAStatements.S_mo_303943
import Mathlib

/-!
The claim fails for `n = 9`. The order "odds, then 2·odds, then 4·odds, …" of `{1, …, 9}` is
`1, 3, 5, 7, 9, 2, 6, 4, 8`, and `σ` reverses positions. So `σ` has the 7-cycle
`1 → 9 → 5 → 7 → 6 → 3 → 8 → 1` and the 2-cycle `2 ↔ 4`. The lcm of the cycle lengths is `14`,
while the longest cycle has length `7`.
-/

open OMA.S_mo_303943

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303943.main) := by
  intro h
  have h9 := h 9 (by norm_num)
  have p1 : Function.IsPeriodicPt (σ 9) 7 1 := by
    show (σ 9)^[7] 1 = 1
    decide
  have p2 : Function.IsPeriodicPt (σ 9) 2 2 := by
    show (σ 9)^[2] 2 = 2
    decide
  have m1 : Function.minimalPeriod (σ 9) 1 = 7 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp p1.minimalPeriod_dvd with h1 | h1
    · exfalso
      have hf := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
      have h91 : σ 9 1 = 9 := by decide
      rw [Function.IsFixedPt, h91] at hf
      norm_num at hf
    · exact h1
  have m2 : Function.minimalPeriod (σ 9) 2 = 2 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp p2.minimalPeriod_dvd with h1 | h1
    · exfalso
      have hf := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
      have h92 : σ 9 2 = 4 := by decide
      rw [Function.IsFixedPt, h92] at hf
      norm_num at hf
    · exact h1
  have hc : ∀ x ∈ Finset.Icc 1 9, (σ 9)^[7] x = x ∨ (σ 9)^[2] x = x := by decide
  have hall : ∀ x ∈ Finset.Icc 1 9, Function.minimalPeriod (σ 9) x ≤ 7 := by
    intro x hx
    rcases hc x hx with h7 | h2
    · exact Function.IsPeriodicPt.minimalPeriod_le (by norm_num) h7
    · exact (Function.IsPeriodicPt.minimalPeriod_le (by norm_num) h2).trans (by norm_num)
  have hsup : (Finset.Icc 1 9).sup (Function.minimalPeriod (σ 9)) ≤ 7 := Finset.sup_le hall
  have hsup7 : 7 ≤ (Finset.Icc 1 9).sup (Function.minimalPeriod (σ 9)) := by
    have := Finset.le_sup (f := Function.minimalPeriod (σ 9))
      (show (1 : ℕ) ∈ Finset.Icc 1 9 by simp)
    rwa [m1] at this
  have d7 : 7 ∣ (Finset.Icc 1 9).lcm (Function.minimalPeriod (σ 9)) := by
    have := Finset.dvd_lcm (f := Function.minimalPeriod (σ 9))
      (show (1 : ℕ) ∈ Finset.Icc 1 9 by simp)
    rwa [m1] at this
  have d2 : 2 ∣ (Finset.Icc 1 9).lcm (Function.minimalPeriod (σ 9)) := by
    have := Finset.dvd_lcm (f := Function.minimalPeriod (σ 9))
      (show (2 : ℕ) ∈ Finset.Icc 1 9 by simp)
    rwa [m2] at this
  have d14 : 2 * 7 ∣ (Finset.Icc 1 9).lcm (Function.minimalPeriod (σ 9)) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 d7
  rw [h9, le_antisymm hsup hsup7] at d14
  norm_num at d14
