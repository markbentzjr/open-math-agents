import OMAStatements.S_mo_98958
import Mathlib

open OMA.S_mo_98958

theorem OMA.solution : type_of% @OMA.S_mo_98958.main := by
  intro n _ H hH
  obtain ⟨⟨h, hh⟩, h0'⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).mp hH
  have h0 : h ≠ 0 := fun e => h0' (Subtype.ext e)
  classical
  apply Matrix.det_zero_of_row_eq (i := 0) (j := (h : ZMod n)) (Ne.symm h0)
  funext x
  simp only [Matrix.of_apply, sub_zero]
  have : x - (h : ZMod n) ∈ H ↔ x ∈ H := by
    constructor
    · intro hx; simpa using H.add_mem hx hh
    · intro hx; exact H.sub_mem hx hh
  by_cases hx : x ∈ H
  · rw [if_pos hx, if_pos (this.mpr hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (this.mp h'))]
