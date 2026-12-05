import OMAStatements.S_oeis_a331788
import Mathlib

-- Problem: oeis-a331788, smallest m such that among any m consecutive digit sums one is divisible by n
-- Upstream: formal-conjectures statements/oeis-a331788.lean:0 (declaration OMA.S_oeis_a331788.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: known. The statement defines a(n) by the closed formula of the OEIS
-- entry (a(9s+t) = 10^s (2t - gcd(t,9) + 1) - 1) and asks for the generating function and the
-- linear recurrence that the entry lists as conjectures of C. Barker (2020); the entry itself
-- already carries the remark that the conjecture is correct. Both are routine consequences of the
-- formula. Nothing new is claimed.
--
-- Proof idea. The formula gives a(m+10) = 10 a(m+1) + 9 (lemma step), hence the recurrence
-- (lemma rec10). The generating function identity is the recurrence read coefficientwise plus
-- the first ten values.

namespace OMA.A331788

/-- Going nine steps up multiplies a(n) + 1 by ten. -/
theorem step (m : ℕ) : OMA.S_oeis_a331788.a (m + 10) = 10 * OMA.S_oeis_a331788.a (m + 1) + 9 := by
  unfold OMA.S_oeis_a331788.a
  have e1 : (m + 10 - 1) / 9 = m / 9 + 1 := by omega
  have e2 : (m + 10 - 1) % 9 = m % 9 := by omega
  have e3 : m + 1 - 1 = m := by omega
  rw [e1, e2, e3, pow_succ]
  ring

theorem rec10 (k : ℕ) : OMA.S_oeis_a331788.a (k + 11)
    = OMA.S_oeis_a331788.a (k + 10) + 10 * OMA.S_oeis_a331788.a (k + 2)
      - 10 * OMA.S_oeis_a331788.a (k + 1) := by
  have h1 := step (k + 1)
  have h2 := step k
  have e : k + 1 + 10 = k + 11 := by ring
  have e' : k + 1 + 1 = k + 2 := by ring
  rw [e, e'] at h1
  rw [h1, h2]
  ring

theorem vals : OMA.S_oeis_a331788.a 1 = 1 ∧ OMA.S_oeis_a331788.a 2 = 3 ∧
    OMA.S_oeis_a331788.a 3 = 3 ∧ OMA.S_oeis_a331788.a 4 = 7 ∧ OMA.S_oeis_a331788.a 5 = 9 ∧
    OMA.S_oeis_a331788.a 6 = 9 ∧ OMA.S_oeis_a331788.a 7 = 13 ∧ OMA.S_oeis_a331788.a 8 = 15 ∧
    OMA.S_oeis_a331788.a 9 = 9 ∧ OMA.S_oeis_a331788.a 10 = 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end OMA.A331788

theorem OMA.solution : type_of% @OMA.S_oeis_a331788.main := by
  refine ⟨?_, ?_⟩
  · have hL : (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a331788.a n)
        * ((1 - PowerSeries.X) * (1 - 10 * PowerSeries.X ^ 9)) : PowerSeries ℤ)
        = PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a331788.a n)
          - PowerSeries.X ^ 1 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a331788.a n)
          - PowerSeries.C 10 * (PowerSeries.X ^ 9 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a331788.a n))
          + PowerSeries.C 10 * (PowerSeries.X ^ 10 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a331788.a n)) := by
      simp only [map_ofNat]
      ring
    have hR : (PowerSeries.X * (1 + 2 * PowerSeries.X + 4 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4
        + 4 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 7 - 6 * PowerSeries.X ^ 8) : PowerSeries ℤ)
        = PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C 4 * PowerSeries.X ^ 4
          + PowerSeries.C 2 * PowerSeries.X ^ 5 + PowerSeries.C 4 * PowerSeries.X ^ 7
          + PowerSeries.C 2 * PowerSeries.X ^ 8 - PowerSeries.C 6 * PowerSeries.X ^ 9 := by
      simp only [map_ofNat]
      ring
    rw [hL, hR]
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := OMA.A331788.vals
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    by_cases hn : n < 11
    · interval_cases n <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      have h := OMA.A331788.rec10 k
      have e1 : k + 11 - 1 = k + 10 := by omega
      have e2 : k + 11 - 9 = k + 2 := by omega
      have e3 : k + 11 - 10 = k + 1 := by omega
      simp only [e1, e2, e3]
      simp
      linarith
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have e1 : k + 11 - 1 = k + 10 := by omega
    have e2 : k + 11 - 9 = k + 2 := by omega
    have e3 : k + 11 - 10 = k + 1 := by omega
    rw [e1, e2, e3]
    exact OMA.A331788.rec10 k
