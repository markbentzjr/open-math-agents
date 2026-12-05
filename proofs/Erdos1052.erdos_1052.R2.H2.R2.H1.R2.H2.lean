import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2

/-!
# Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H2

The easy case of the split: if one of the two primes is at most `c`, so is their minimum.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2.H2 := by
  intro c _ _ a S
  dsimp only
  intro _ _ _ _ _ p r _ _ _ h
  rcases h with h | h
  · exact (min_le_left p r).trans h
  · exact (min_le_right p r).trans h
