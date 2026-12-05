import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H1`

From `16 * C + 1 ≤ T.card` and `B.card ^ 2 ≤ C * T.card`, squaring gives
`(4 * B.card) ^ 2 = 16 * B.card ^ 2 ≤ 16 * C * T.card < T.card ^ 2`, hence
`4 * B.card < T.card` and `3 * T.card ≤ 4 * (T \ B).card`.
-/

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3
-- Credit: @mjsechrest2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H1 := by
  intro C T B hT hBT hB
  have h1 : 4 * B.card < T.card := by
    nlinarith
  have hcard : (T \ B).card = T.card - B.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBT]
  have hle : B.card ≤ T.card := Finset.card_le_card hBT
  exact ⟨h1, by omega⟩
