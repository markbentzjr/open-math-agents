import OMAStatements.S_mo_192035
import Mathlib

open OMA.S_mo_192035

theorem OMA.solution : type_of% @OMA.S_mo_192035.main := by
  intro m a _ k hk
  unfold entropy
  have hs : ∑ j, k * a j = k * ∑ j, a j := (Finset.mul_sum _ _ _).symm
  have h : ∀ i, k * a i / ∑ j, k * a j = a i / ∑ j, a j := by
    intro i
    rw [hs, mul_div_mul_left _ _ hk.ne']
  simp only [h]
