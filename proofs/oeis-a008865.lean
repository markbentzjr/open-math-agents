import OMAStatements.S_oeis_a008865
import Mathlib

/-!
# A008865: the gap above the next square in Bertrand's interval

`2n² - (n + 1)² = n² - 2n - 1 = (n - 1)² - 2 = a(n - 1)`, and the gap grows by
`(2(n + 1)² - (n + 2)²) - (2n² - (n + 1)²) = 2n - 1 > 0`.
-/

namespace OMA.P008865

open OMA.S_oeis_a008865

theorem main' : ∀ n : ℕ, 2 ≤ n →
    upperEndpointGap n = a (n - 1) ∧ upperEndpointGap n < upperEndpointGap (n + 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · simp only [upperEndpointGap, a, Nat.add_sub_cancel]
    push_cast
    ring
  · simp only [upperEndpointGap]
    push_cast
    nlinarith

end OMA.P008865

theorem OMA.solution : type_of% @OMA.S_oeis_a008865.main := OMA.P008865.main'
