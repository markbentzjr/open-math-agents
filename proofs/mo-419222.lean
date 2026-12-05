import OMAStatements.S_mo_419222
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

open OMA.S_mo_419222

theorem OMA.solution : type_of% @OMA.S_mo_419222.main := by
  intro L f g hg hbound
  have hn (n : ℕ) : ‖f n‖ ≤ g n := lp.norm_le_of_forall_le' (g n) (hbound n)
  have hs : Summable f := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hg).of_norm
  refine ⟨∑' n, f n, ?_, hs.hasSum.mapL L⟩
  intro t
  exact hs.hasSum.mapL (lp.evalCLM ℂ (fun _ : NNReal => ℂ) ⊤ t)
