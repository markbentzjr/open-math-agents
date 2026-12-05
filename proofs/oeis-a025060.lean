import OMAStatements.S_oeis_a025060

-- Original proof: @Raimo33. Retains the construction t = |z| + 3.
theorem OMA.solution : type_of% @OMA.S_oeis_a025060.main := by
  intro z
  let t := |z| + 3
  refine ⟨t, 1 - t, z + t ^ 2 - t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [t] <;> nlinarith [neg_abs_le z, le_abs_self z, abs_nonneg z]
