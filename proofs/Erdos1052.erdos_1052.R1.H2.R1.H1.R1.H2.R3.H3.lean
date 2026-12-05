import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H3: for odd z, z^e + 1 is (z + 1) times an odd number when e is odd, and is 2 mod 4 when e is even.

namespace OMA.P_Erdos1052_v2shift

lemma key (z e k : ℕ) (hz : Odd z) (h : 2 ^ k ∣ 1 + z ^ e) : 2 ^ k ∣ 1 + z := by
  have hz2 : z % 2 = 1 := Nat.odd_iff.mp hz
  rcases Nat.even_or_odd' e with ⟨t, rfl | rfl⟩
  · have hsq : (1 + z ^ (2 * t)) % 4 = 2 := by
      have hzt : (z ^ t) % 2 = 1 := Nat.odd_iff.mp hz.pow
      rw [mul_comm, pow_mul]
      have h13 : (z ^ t) % 4 = 1 ∨ (z ^ t) % 4 = 3 := by omega
      rcases h13 with h1 | h1 <;> simp [Nat.add_mod, Nat.pow_mod, h1]
    match k, h with
    | 0, _ => simp
    | 1, _ => exact Nat.dvd_of_mod_eq_zero (by omega)
    | (k + 2), h =>
      exfalso
      have h4 : 4 ∣ 1 + z ^ (2 * t) := dvd_trans ⟨2 ^ k, by ring⟩ h
      omega
  · have hint : ((2 : ℤ) ^ k) ∣ ((1 + z ^ (2 * t + 1) : ℕ) : ℤ) := by exact_mod_cast h
    obtain ⟨m, hm⟩ := hz
    have g := geom_sum_mul ((z : ℤ) ^ 2) t
    have fact : ((1 + z ^ (2 * t + 1) : ℕ) : ℤ) = ((1 + z : ℕ) : ℤ) *
        (1 + 2 * ((z : ℤ) * (m : ℤ) * ∑ i ∈ Finset.range t, ((z : ℤ) ^ 2) ^ i)) := by
      have hp : (z : ℤ) ^ (2 * t + 1) = (z : ℤ) * (((z : ℤ) ^ 2) ^ t - 1) + z := by
        rw [← pow_mul]; ring
      have hzm : (z : ℤ) = 2 * m + 1 := by exact_mod_cast hm
      push_cast
      rw [hp, ← g]
      have hz1 : (z : ℤ) ^ 2 - 1 = ((z : ℤ) + 1) * (2 * m) := by rw [hzm]; ring
      rw [hz1]; ring
    rw [fact] at hint
    have hcop : IsCoprime ((2 : ℤ) ^ k)
        (1 + 2 * ((z : ℤ) * (m : ℤ) * ∑ i ∈ Finset.range t, ((z : ℤ) ^ 2) ^ i)) :=
      IsCoprime.pow_left ⟨-((z : ℤ) * (m : ℤ) * ∑ i ∈ Finset.range t, ((z : ℤ) ^ 2) ^ i), 1, by ring⟩
    have hfin : ((2 : ℤ) ^ k) ∣ ((1 + z : ℕ) : ℤ) := hcop.dvd_of_dvd_mul_right hint
    exact_mod_cast hfin

theorem main3 : ∀ z e : ℕ, Odd z → (1 + z^e).factorization 2 ≤ (1+z).factorization 2 := by
  intro z e hz
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1
    (key z e _ hz (Nat.ordProj_dvd _ 2))

end OMA.P_Erdos1052_v2shift

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H3 :=
  OMA.P_Erdos1052_v2shift.main3
