import OMAStatements.S_oeis_a242364
import Mathlib

/-!
# A disproof of the statement for OEIS A242364

The parity assertion fails at `d = 2` (printed row 3). The ball of radius one is `{1, 0, 2}`
and its children are `{0, 2, 4} ∪ {0, 1, -1} ∪ {1, 2, 0}`, so the shell at distance two is
`{-1, 4}`. It has one even element, while the statement asks for `2 * Nat.fib 1 = 2` of them
(and for `2 * Nat.fib 0 = 0` odd elements, while `-1` is odd). The kernel evaluates the shell.

The counterexample was found by our own exact computation of the shells (lane failfix).
-/

open OMA.S_oeis_a242364 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242364.main) := by
  intro h
  have h2 := (h.2 2 le_rfl).1
  have hc : (evens (shell 2)).card = 1 := by decide
  rw [hc] at h2
  simp at h2
