import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

/-!
# Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H1

If `32 ∣ 1 + q` then `q % 8 = 7`, so `2` is a square in `ZMod q`, say `2 = x²`, and Fermat gives
`2 ^ m = x ^ (q - 1) = 1` for `m = (q - 1) / 2`, which is odd. If also `2 ^ a = -1`, then
`-1 = (-1) ^ m = (2 ^ a) ^ m = (2 ^ m) ^ a = 1`, so `q ∣ 2`, which is impossible.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H1 := by
  intro q a hq h32 hdvd
  haveI := Fact.mk hq
  have hq8 : q % 8 = 7 := by omega
  have hq2 : q ≠ 2 := by omega
  have hnot2 : ¬ ((2 : ℕ) : ZMod q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr hq8)
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hnot2
    push_cast
    simpa using hx
  have hferm : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hqm : q - 1 = 2 * ((q - 1) / 2) := by omega
  have hmodd : ((q - 1) / 2) % 2 = 1 := by omega
  have h2m : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hx, ← sq, ← pow_mul, ← hqm, hferm]
  have ha : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h1 : ((2 : ZMod q) ^ a) ^ ((q - 1) / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h2m, one_pow]
  rw [ha, Odd.neg_one_pow (Nat.odd_iff.mpr hmodd)] at h1
  apply hnot2
  push_cast
  linear_combination -h1
