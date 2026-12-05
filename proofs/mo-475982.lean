import OMAStatements.S_mo_475982
import Mathlib

open OMA.S_mo_475982

theorem OMA.solution : type_of% @OMA.S_mo_475982.main := by
  intro X _ x r hr
  constructor
  · intro h
    let ε := (2 * r - Metric.diam (Metric.ball x r)) / 4
    refine ⟨ε, by dsimp [ε]; linarith, ?_⟩
    intro y z hy hyr hz hzr
    have hyb : y ∈ Metric.ball x r := Metric.mem_ball.mpr (by rwa [dist_comm])
    have hzb : z ∈ Metric.ball x r := Metric.mem_ball.mpr (by rwa [dist_comm])
    have hd := Metric.dist_le_diam_of_mem Metric.isBounded_ball hyb hzb
    dsimp [gromovProduct, ε] at *
    linarith
  · rintro ⟨ε, hε, hannulus⟩
    let δ := min ε r
    have hδ : 0 < δ := lt_min hε hr
    have hδr : δ ≤ r := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    have hd : Metric.diam (Metric.ball x r) ≤ 2 * r - δ := by
      apply Metric.diam_le_of_forall_dist_le (by linarith)
      intro y hy z hz
      have hyr : dist x y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy
      have hzr : dist x z < r := by rw [dist_comm]; exact Metric.mem_ball.mp hz
      have ht := dist_triangle_left y z x
      by_cases hy' : r - ε < dist x y
      · by_cases hz' : r - ε < dist x z
        · have h := hannulus y z hy' hyr hz' hzr
          dsimp [gromovProduct] at h
          linarith
        · linarith
      · linarith
    linarith
