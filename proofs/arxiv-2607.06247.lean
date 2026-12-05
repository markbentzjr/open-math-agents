import OMAStatements.S_arxiv_2607_06247
import Mathlib

open OMA.S_arxiv_2607_06247

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247.main := by
  intro n τ
  constructor
  · intro hav i j hij hi _
    by_contra hlt
    have hji : τ j < τ i := by
      rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
      · exact h
      · exact absurd (τ.injective h) (ne_of_gt hij)
    simp only [IsLRMax, not_forall, not_lt] at hi
    obtain ⟨a, hai, hle⟩ := hi
    have hlt' : τ i < τ a := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (τ.injective h).symm (ne_of_lt hai)
    exact hav ⟨a, i, j, hai, hij, hji, hlt'⟩
  · intro h ⟨a, b, c, hab, hbc, hcb, hba⟩
    have nb : ¬ IsLRMax τ b := fun hm => absurd (hm a hab) (not_lt.mpr hba.le)
    have nc : ¬ IsLRMax τ c := fun hm =>
      absurd (hm a (hab.trans hbc)) (not_lt.mpr (hcb.trans hba).le)
    exact absurd (h b c hbc nb nc) (not_lt.mpr hcb.le)
