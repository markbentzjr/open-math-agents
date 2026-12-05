import OMAStatements.S_oeis_a275545
import Mathlib

/-! Proof. Negation conjugates the two maps: `3 (-x) - 1 = -(3 x + 1)` and `(-x) / 2 = -(x / 2)`.
So by induction `level (-1) i` is the image of `level 1 i` under `x ↦ -x`, which is injective,
hence both levels have the same cardinality for every `i`, and the two sequences agree. -/

open OMA.S_oeis_a275545 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275545.main := by
  have hlev : ∀ i, level (-1) i = (level 1 i).image (fun x => -x) := by
    intro i
    induction i with
    | zero => simp [level]
    | succ i ih =>
      rw [level, level, step, step, ih, Finset.image_union, Finset.image_image, Finset.image_image,
        Finset.image_image, Finset.image_image]
      congr 1
      · apply Finset.image_congr
        intro x _
        simp only [Function.comp_apply]
        ring
      · apply Finset.image_congr
        intro x _
        simp only [Function.comp_apply]
        ring
  have hcard : ∀ i, (level (-1) i).card = (level 1 i).card := by
    intro i
    rw [hlev]
    exact Finset.card_image_of_injective _ neg_injective
  intro n
  cases n with
  | zero => rfl
  | succ n => simp only [a, hcard]
