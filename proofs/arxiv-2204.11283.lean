import OMAStatements.S_arxiv_2204_11283
import Mathlib

-- Problem arxiv-2204.11283: for a connected graph G on n >= 2 vertices, closeness(G) * meanDistance(G) >= 1.
-- Upstream: statements/arxiv-2204.11283.lean (declaration OMA.S_arxiv_2204_11283.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Let s_v be the sum of the distances from v; s_v > 0 because G is connected and has another vertex.
-- Then closeness * meanDistance = (sum_v 1/s_v) * (sum_v s_v) / n^2, and (sum_v 1/s_v) * (sum_v s_v) >= n^2
-- by the Cauchy-Schwarz inequality (in the form n^2 / sum_v s_v <= sum_v 1/s_v).

open OMA.S_arxiv_2204_11283

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_11283.main := by
  intro V _ G hG hcard
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hne0 : (Fintype.card V : ℝ) ≠ 0 := hn0.ne'
  have hne1 : (Fintype.card V : ℝ) - 1 ≠ 0 := hn1.ne'
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpos : ∀ v : V, 0 < totalDistance G v := by
    intro v
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
    have h1 : 0 < G.dist v w := hG.pos_dist_of_ne (Ne.symm hw)
    have h2 : (G.dist v w : ℝ) ≤ totalDistance G v :=
      Finset.single_le_sum (f := fun w => (G.dist v w : ℝ)) (fun i _ => Nat.cast_nonneg _)
        (Finset.mem_univ w)
    have h3 : (0 : ℝ) < (G.dist v w : ℝ) := by exact_mod_cast h1
    linarith
  have hS : 0 < ∑ v : V, totalDistance G v :=
    Finset.sum_pos (fun v _ => hpos v) Finset.univ_nonempty
  have hT := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset V) (fun _ => (1 : ℝ))
    (g := fun v => totalDistance G v) (fun v _ => hpos v)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_pow] at hT
  rw [div_le_iff₀ hS] at hT
  have key : closeness G * meanDistance G =
      (∑ v : V, 1 / totalDistance G v) * (∑ v : V, totalDistance G v) / (Fintype.card V : ℝ) ^ 2 := by
    unfold closeness meanDistance vertexCloseness
    have e1 : ∑ v : V, ((Fintype.card V : ℝ) - 1) / totalDistance G v =
        ((Fintype.card V : ℝ) - 1) * ∑ v : V, 1 / totalDistance G v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    have e2 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) = ∑ v : V, totalDistance G v := rfl
    rw [e1, e2]
    generalize (∑ v : V, 1 / totalDistance G v) = H
    generalize (∑ v : V, totalDistance G v) = S
    field_simp
  rw [key, le_div_iff₀ (by positivity), one_mul]
  exact hT
