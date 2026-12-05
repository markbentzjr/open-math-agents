import OMAStatements.S_mo_501760
import Mathlib

-- Problem mo-501760: the asker's multiset claim is false.
-- Upstream: statements/mo-501760.lean (declaration OMA.S_mo_501760.main)
-- Credit: @marcusbuffett (counterexample from a MathOverflow comment on question 501760,
-- confirmed there by the asker)
--
-- Counterexample with k = 4: A = (1,1,2,3), A' = (2,1,3,1), B = (3,1,2,1), B' = (1,1,3,2).
-- Middle entries agree, the boundary multisets are both {1,1,2,3}, and
-- N(A) + N(A') = N(B) + N(B') = {1,1,2,2,3,3,4,4,5,5,6,6,7,7,7,7}, but
-- N(A) = {1,2,3,4,5,6,7,7}, N(A') = {1,2,3,4,5,6,7,7} differ from N(B) = {1,3,3,4,4,6,7,7}.
-- Reversal does not change N, so no choice of reversals and swap helps.

open OMA.S_mo_501760

private def A0 : Fin 4 → ℕ := ![1, 1, 2, 3]
private def A1 : Fin 4 → ℕ := ![2, 1, 3, 1]
private def B0 : Fin 4 → ℕ := ![3, 1, 2, 1]
private def B1 : Fin 4 → ℕ := ![1, 1, 3, 2]

private theorem hsum : N A0 + N A1 = N B0 + N B1 := by decide +kernel

private theorem hno : ¬ ∃ (swap rA rA' rB rB' : Bool),
      let C := rev? rB (if swap then B1 else B0)
      let C' := rev? rB' (if swap then B0 else B1)
      ({N (rev? rA A0), N (rev? rA' A1)} : Multiset (Multiset ℕ)) = {N C, N C'} := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501760.main) := by
  intro h
  exact hno (h 4 (le_refl 4) A0 A1 B0 B1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) hsum)
