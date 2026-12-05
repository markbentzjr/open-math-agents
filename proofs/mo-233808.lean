import OMAStatements.S_mo_233808
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233808.main := by
  refine ⟨?_, ?_⟩
  · have h1 : AnalyticOn ℝ (fun p : ℝ × ℝ => p.1) Set.univ := analyticOnNhd_fst.analyticOn
    have h2 : AnalyticOn ℝ (fun p : ℝ × ℝ => p.2) Set.univ := analyticOnNhd_snd.analyticOn
    exact (h1.pow 2).add (h2.pow 2)
  · ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩; norm_num
