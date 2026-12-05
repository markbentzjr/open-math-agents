import OMAStatements.S_mo_44517
import Mathlib

open OMA.S_mo_44517

theorem OMA.solution : type_of% @OMA.S_mo_44517.main := by
  rintro a ⟨h0, hr⟩ ⟨op, hop⟩
  have h1 (x : ℕ) : a 1 x = x := by
    simpa [Finset.sum_range_succ, h0] using hr 0 x
  have op21 : op 2 1 = 3 := by
    simpa [Finset.sum_range_succ, h0, h1] using hop 1 2 1 (by decide)
  have h2 (x : ℕ) : a 2 x = x*x + ∑ k ∈ Finset.range x, k := by
    simpa [Finset.sum_range_succ, h0, h1] using hr 1 x
  have bad := hop 2 2 1 (by decide)
  norm_num [op21, Finset.sum_range_succ, h0, h1, h2, Nat.choose] at bad
