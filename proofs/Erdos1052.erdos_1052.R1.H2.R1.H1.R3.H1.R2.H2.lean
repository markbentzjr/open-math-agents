import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H2

For any odd prime `z`, `(ZMod z)ˣ` has order `z - 1`, so `orderOf (2 : ZMod z) ∣ z - 1`. When
`orderOf (2 : ZMod z)` is even with half-order `d > 0`, `2 * d = orderOf (2 : ZMod z)` divides
`z - 1 > 0`, giving `2 * d + 1 ≤ z`. Moreover, if `d ∣ a` with `1 ≤ a` and `Odd (a / d)`, then
`(a / d).factorization 2 = 0`, so `d.factorization 2 = a.factorization 2`.
Credit: @Cameron-Lyons (over reduction R2 by @DPS0340 and R3 by @Narden91).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H2 := by
  intro a z ha hz hz2 d hd0 hkeven hda hqodd
  let : Fact z.Prime := ⟨hz⟩
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h
    have hzd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzd).resolve_left hz.ne_one)
  let u : (ZMod z)ˣ := Units.mk0 (2 : ZMod z) h2ne
  have hord_eq : orderOf (2 : ZMod z) = orderOf u := orderOf_units (y := u)
  have hdvd_card : orderOf u ∣ Fintype.card (ZMod z)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hz, ← hord_eq] at hdvd_card
  have h2d : 2 * d = orderOf (2 : ZMod z) := by
    obtain ⟨t, ht⟩ := hkeven
    change 2 * (orderOf (2 : ZMod z) / 2) = orderOf (2 : ZMod z)
    omega
  have h2d_dvd : 2 * d ∣ z - 1 := h2d.symm ▸ hdvd_card
  have hz3 : 3 ≤ z := by
    have := hz.two_le
    omega
  have h2d_le : 2 * d + 1 ≤ z := by
    have hle : 2 * d ≤ z - 1 := Nat.le_of_dvd (by omega) h2d_dvd
    omega
  have hv2 : d.factorization 2 = a.factorization 2 := by
    have hmul : d * (a / d) = a := Nat.mul_div_cancel' hda
    have hq_ne : a / d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hq_not_even : ¬ 2 ∣ a / d := by
      obtain ⟨t, ht⟩ := hqodd
      omega
    have hq_fac : (a / d).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hq_not_even
    rw [← hmul, Nat.factorization_mul hd0.ne' hq_ne, Finsupp.add_apply, hq_fac, add_zero]
  exact ⟨h2d_dvd, h2d_le, hv2⟩
