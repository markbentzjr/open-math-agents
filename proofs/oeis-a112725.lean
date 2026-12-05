import OMAStatements.S_oeis_a112725
import Mathlib

open OMA.S_oeis_a112725 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a112725.main) := by
  intro h
  have h5 := h 5 (by norm_num)
  have hle : A062567 (3 ^ 5) ≤ 4899999987 := by
    apply Nat.sInf_le
    refine ⟨by norm_num, by norm_num, ?_⟩
    norm_num [rev, Nat.ofDigits]
  rw [h5] at hle
  norm_num at hle
