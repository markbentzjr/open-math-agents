import OMAStatements.S_mo_120415
import Mathlib

namespace OMA.P120415

lemma irr (m : ℕ) (i j : ℤ) (x1 x2 : ℝ) (h1 : x1 = (i : ℝ) / 2 ^ m) (h2 : x2 = (j : ℝ) / 2 ^ m)
    (h : x1 - x2 = Real.pi) : False := by
  apply irrational_pi
  refine ⟨((i - j : ℤ) : ℚ) / 2 ^ m, ?_⟩
  push_cast
  rw [← h, h1, h2]
  ring

end OMA.P120415

open OMA.P120415 in
theorem OMA.solution : type_of% @OMA.S_mo_120415.main := by
  intro m n i j x1 x2 h S L
  rintro ⟨C, hC, -, hcase⟩
  have hx1 : x1 = (i : ℝ) / 2 ^ m := rfl
  have hx2 : x2 = (j : ℝ) / 2 ^ m := rfl
  rcases hcase with ⟨⟨a, haC, ha⟩, ⟨b, hbC, hb⟩⟩ | ⟨⟨a, haC, ha⟩, ⟨b, hbC, hb⟩⟩
  · obtain ⟨haL, haS⟩ := hC haC
    obtain ⟨hbL, hbS⟩ := hC hbC
    have haL' : a.1 = Real.pi + a.2 := haL
    have hbL' : b.1 = Real.pi + b.2 := hbL
    obtain ⟨a1, a2, a3, a4⟩ := haS
    obtain ⟨b1, b2, b3, b4⟩ := hbS
    exact irr m i j x1 x2 hx1 hx2 (by linarith)
  · obtain ⟨haL, haS⟩ := hC haC
    obtain ⟨hbL, hbS⟩ := hC hbC
    have haL' : a.1 = Real.pi + a.2 := haL
    have hbL' : b.1 = Real.pi + b.2 := hbL
    obtain ⟨a1, a2, a3, a4⟩ := haS
    obtain ⟨b1, b2, b3, b4⟩ := hbS
    exact irr m i j x1 x2 hx1 hx2 (by linarith)
