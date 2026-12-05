import OMAStatements.S_mo_222135
import Mathlib

-- Problem mo-222135: the suspected formula minEdges n m k = m + (n - m) k (for 0 < k < m < n < (k + 1) m) is
-- false.
-- Upstream: statements/mo-222135.lean (declaration OMA.S_mo_222135.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Counterexample: n = 8, m = 5, k = 4, where the formula gives 5 + 3 * 4 = 17. Join the 8 left vertices to
-- the two ends of 8 different edges of the complete graph K_5 on the right side (16 edges in total). Any 4
-- left vertices correspond to 4 different edges of K_5, which cover at least 4 vertices (3 vertices carry
-- only 3 edges), so every 4-subset has at least 4 neighbours. Hence the minimum is at most 16 < 17.

open OMA.S_mo_222135

private def E0 : Finset (Fin 8 × Fin 5) :=
  {(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 3), (3, 0), (3, 4), (4, 1), (4, 2), (5, 1), (5, 3),
    (6, 1), (6, 4), (7, 2), (7, 3)}

private theorem hE0 : KNbhd 8 5 4 E0 := by
  unfold KNbhd
  decide +kernel

private theorem cE0 : E0.card = 16 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222135.main) := by
  intro h
  have h1 := h 8 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : minEdges 8 5 4 ≤ 16 := Nat.sInf_le ⟨E0, hE0, cE0⟩
  rw [h1] at h2
  norm_num at h2
