import OMAStatements.S_mo_286370
import Mathlib

open OMA.S_mo_286370

theorem OMA.solution : type_of% @OMA.S_mo_286370.main := by
  intro p h1 h2
  have hq : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have ht : 0 < p - 1 / 2 := by linarith
  have h4 : 0 < 1 - 4 * (p * (1 - p)) := by nlinarith
  have e1 : P p 2 2 - P p 4 1 = (p - 1 / 2) * (16 * (p * (1 - p)) ^ 4) := by
    simp only [P, W]; ring
  have e2 : P p 3 2 - P p 6 1 = (p - 1 / 2) * ((p * (1 - p)) ^ 6 * (384 + 192 * (p * (1 - p)))) := by
    simp only [P, W]; ring
  have e3 : P p 2 3 - P p 6 1 = (p - 1 / 2) * ((p * (1 - p)) ^ 6 * (324 + 432 * (p * (1 - p)))) := by
    simp only [P, W]; ring
  have e4 : P p 3 2 - P p 2 3 = (p - 1 / 2) * (60 * (p * (1 - p)) ^ 6 * (1 - 4 * (p * (1 - p)))) := by
    simp only [P, W]; ring
  have e5 : P p 4 2 - P p 2 4 = (p - 1 / 2) *
      (1680 * (p * (1 - p)) ^ 8 * (1 - 4 * (p * (1 - p))) * (1 + 2 * (p * (1 - p)))) := by
    simp only [P, W]; ring
  have e6 : P p 4 1 = P p 1 4 := by simp only [P, W]; ring
  have e7 : P p 6 1 = P p 1 6 := by simp only [P, W]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨e6, e7⟩, ?_, ?_⟩
  · have : 0 < P p 2 2 - P p 4 1 := by rw [e1]; positivity
    linarith
  · have : 0 < P p 3 2 - P p 6 1 := by rw [e2]; positivity
    linarith
  · have : 0 < P p 2 3 - P p 6 1 := by rw [e3]; positivity
    linarith
  · have : 0 < P p 3 2 - P p 2 3 := by rw [e4]; positivity
    linarith
  · have : 0 < P p 4 2 - P p 2 4 := by rw [e5]; positivity
    linarith
