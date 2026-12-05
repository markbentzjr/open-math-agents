import OMAStatements.S_oeis_a245094
import Mathlib

-- Problem: oeis-a245094, squares count in the n-th generation of a Pythagoras tree variation
-- Upstream: formal-conjectures statements/oeis-a245094.lean:0 (declaration OMA.S_oeis_a245094.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the statement defines a(n) by the recursion of the PARI program of
-- the OEIS entry (a(n) = a(n-1) + 3 or 6 by parity from n = 7 on). With that definition the
-- formulas that the entry lists as conjectures of C. Barker (2014) and the remark of A. Friedlich
-- (2015) are routine consequences, proved here by induction. This does not prove that the
-- geometric construction of the entry follows the program; nothing new is claimed.
--
-- Proof idea. Induction gives a(2k+6) = 9k+24 and a(2k+7) = 9k+27 (lemma closed). The closed
-- form, the order 3 recurrence and the interlaced polynomials follow by arithmetic, and the
-- generating function identity is the recurrence read coefficientwise plus nine initial values.

namespace OMA.A245094

theorem a_step (n : ℕ) : OMA.S_oeis_a245094.a (n + 7)
    = OMA.S_oeis_a245094.a (n + 6) + (if (n + 7) % 2 = 1 then 3 else 6) := by
  rw [OMA.S_oeis_a245094.a]

theorem a_six : OMA.S_oeis_a245094.a 6 = 24 := by
  rw [OMA.S_oeis_a245094.a]

/-- Closed form from index 6 on, written without subtraction. -/
theorem closed (k : ℕ) : OMA.S_oeis_a245094.a (2 * k + 6) = 9 * k + 24 ∧
    OMA.S_oeis_a245094.a (2 * k + 7) = 9 * k + 27 := by
  induction k with
  | zero =>
    refine ⟨a_six, ?_⟩
    have h := a_step 0
    rw [a_six] at h
    simpa using h
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : 2 * (k + 1) + 6 = (2 * k + 1) + 7 := by ring
    have e2 : 2 * (k + 1) + 7 = (2 * k + 2) + 7 := by ring
    have s1 := a_step (2 * k + 1)
    have s2 := a_step (2 * k + 2)
    have c1 : (2 * k + 1 + 7) % 2 = 0 := by omega
    have c2 : (2 * k + 2 + 7) % 2 = 1 := by omega
    have f1 : 2 * k + 1 + 6 = 2 * k + 7 := by ring
    have f2 : 2 * k + 2 + 6 = 2 * k + 1 + 7 := by ring
    rw [c1, f1, h2] at s1
    rw [c2, f2] at s2
    simp only [zero_ne_one, if_false] at s1
    rw [s1] at s2
    simp only [if_true] at s2
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · rw [s1]
      ring
    · rw [s2]
      ring

theorem a_small : OMA.S_oeis_a245094.a 0 = 1 ∧ OMA.S_oeis_a245094.a 1 = 2 ∧
    OMA.S_oeis_a245094.a 2 = 4 ∧ OMA.S_oeis_a245094.a 3 = 8 ∧ OMA.S_oeis_a245094.a 4 = 13 ∧
    OMA.S_oeis_a245094.a 5 = 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [OMA.S_oeis_a245094.a]

/-- The recurrence from index 9 on, written with shifted indices. -/
theorem rec3 (j : ℕ) : (OMA.S_oeis_a245094.a (j + 9) : ℤ)
    = OMA.S_oeis_a245094.a (j + 8) + OMA.S_oeis_a245094.a (j + 7)
      - OMA.S_oeis_a245094.a (j + 6) := by
  rcases Nat.even_or_odd' j with ⟨k, hk | hk⟩
  · subst hk
    have h9 := (closed (k + 1)).2
    have h8 := (closed (k + 1)).1
    have h7 := (closed k).2
    have h6 := (closed k).1
    have e9 : 2 * (k + 1) + 7 = 2 * k + 9 := by ring
    have e8 : 2 * (k + 1) + 6 = 2 * k + 8 := by ring
    rw [e9] at h9
    rw [e8] at h8
    rw [h9, h8, h7, h6]
    push_cast
    ring
  · subst hk
    have h9 := (closed (k + 2)).1
    have h8 := (closed (k + 1)).2
    have h7 := (closed (k + 1)).1
    have h6 := (closed k).2
    have e9 : 2 * (k + 2) + 6 = 2 * k + 1 + 9 := by ring
    have e8 : 2 * (k + 1) + 7 = 2 * k + 1 + 8 := by ring
    have e7 : 2 * (k + 1) + 6 = 2 * k + 1 + 7 := by ring
    have e6 : 2 * k + 7 = 2 * k + 1 + 6 := by ring
    rw [e9] at h9
    rw [e8] at h8
    rw [e7] at h7
    rw [e6] at h6
    rw [h9, h8, h7, h6]
    push_cast
    ring

end OMA.A245094

theorem OMA.solution : type_of% @OMA.S_oeis_a245094.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have h := (OMA.A245094.closed k).1
      have e : 2 * k + 6 = 2 * (k + 3) := by ring
      rw [e] at h
      rw [hm, h, pow_mul]
      push_cast
      norm_num
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have h := (OMA.A245094.closed k).2
      have e : 2 * k + 7 = 2 * (k + 3) + 1 := by ring
      rw [e] at h
      rw [hm, h, pow_succ, pow_mul]
      push_cast
      norm_num
      ring
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have e1 : j + 9 - 1 = j + 8 := by omega
    have e2 : j + 9 - 2 = j + 7 := by omega
    have e3 : j + 9 - 3 = j + 6 := by omega
    rw [e1, e2, e3]
    exact OMA.A245094.rec3 j
  · have hL : (PowerSeries.mk (fun n => (OMA.S_oeis_a245094.a n : ℤ))
        * ((PowerSeries.X - 1) ^ 2 * (PowerSeries.X + 1)) : PowerSeries ℤ)
        = PowerSeries.X ^ 3 * PowerSeries.mk (fun n => (OMA.S_oeis_a245094.a n : ℤ))
          - PowerSeries.X ^ 2 * PowerSeries.mk (fun n => (OMA.S_oeis_a245094.a n : ℤ))
          - PowerSeries.X ^ 1 * PowerSeries.mk (fun n => (OMA.S_oeis_a245094.a n : ℤ))
          + PowerSeries.mk (fun n => (OMA.S_oeis_a245094.a n : ℤ)) := by
      ring
    have hR : (2 * PowerSeries.X ^ 8 - 4 * PowerSeries.X ^ 7 - PowerSeries.X ^ 6
        + 3 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3
        + PowerSeries.X ^ 2 + PowerSeries.X + 1 : PowerSeries ℤ)
        = PowerSeries.C 2 * PowerSeries.X ^ 8 - PowerSeries.C 4 * PowerSeries.X ^ 7
          - PowerSeries.X ^ 6 + PowerSeries.C 3 * PowerSeries.X ^ 5
          + PowerSeries.C 3 * PowerSeries.X ^ 4 + PowerSeries.C 3 * PowerSeries.X ^ 3
          + PowerSeries.X ^ 2 + PowerSeries.X ^ 1 + PowerSeries.X ^ 0 := by
      simp only [map_ofNat]
      ring
    rw [hL, hR]
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := OMA.A245094.a_small
    have v6 := OMA.A245094.a_six
    have v7 := (OMA.A245094.closed 0).2
    have v8 := (OMA.A245094.closed 1).1
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    by_cases hn : n < 9
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
      have h := OMA.A245094.rec3 j
      have e1 : j + 9 - 1 = j + 8 := by omega
      have e2 : j + 9 - 2 = j + 7 := by omega
      have e3 : j + 9 - 3 = j + 6 := by omega
      simp only [e1, e2, e3]
      simp
      linarith
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have h1 := (OMA.A245094.closed k).1
    have h2 := (OMA.A245094.closed k).2
    have e1 : 2 * k + 6 = 2 * (k + 3) := by ring
    have e2 : 2 * k + 7 = 2 * (k + 3) + 1 := by ring
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · have e3 : 3 * (k + 3) - 1 = 3 * k + 8 := by omega
      rw [e3]
      ring
    · ring
