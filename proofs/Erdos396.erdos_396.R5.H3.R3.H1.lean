import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3.H1 := fun p q i hp h2i => by
  have : Fact p.Prime := ⟨hp⟩
  have hL := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * (p * q + i)) (p * q + i) p _
  rw [show 2 * (p * q + i) = 2 * i + p * (2 * q) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2i,
    Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h2i, zero_add,
    show p * q + i = i + p * q by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add] at hL
  have hci : ¬ p ∣ (2 * i).choose i := fun hd => by
    have hf : p ∣ (2 * i).factorial :=
      Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega) ▸ (hd.mul_right _).mul_right _
    have := hp.dvd_factorial.mp hf; omega
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (p * q + i) = 2 * i + p * (2 * q) by ring, show p * q + i = i + p * q by ring,
    hL.dvd_iff dvd_rfl, hp.dvd_mul]
  simp [hci]
