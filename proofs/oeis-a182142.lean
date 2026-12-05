import OMAStatements.S_oeis_a182142

open OMA.S_oeis_a182142

private theorem sigma_mul {m n : ℕ} (h : m.Coprime n) :
    sigma (m * n) = sigma m * sigma n :=
  h.sum_divisors_mul

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = 1 + p := by
  unfold sigma
  simpa [Finset.sum_range_succ] using (Nat.sum_divisors_prime_pow
    (k := 1) (f := id) hp)

private theorem sigma_136 : sigma 136 = 270 := by
  have h : sigma (2 ^ 3) = 15 := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  rw [show 136 = 2 ^ 3 * 17 by decide, sigma_mul (by decide), h,
    sigma_prime (by norm_num : Nat.Prime 17)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182142.main) := by
  have hM : sigma 9112 = 18360 := by
    rw [show 9112 = 136 * 67 by decide, sigma_mul (by decide), sigma_136,
      sigma_prime (by norm_num : Nat.Prime 67)]
  have hN : sigma 172923592 = 345847320 := by
    rw [show 172923592 = (136 * 137) * 9281 by decide,
      sigma_mul (by decide), sigma_mul (by decide : Nat.Coprime 136 137),
      sigma_136, sigma_prime (by norm_num : Nat.Prime 137),
      sigma_prime (by norm_num : Nat.Prime 9281)]
  have abM : OMA.S_oeis_a182142.Ab 9112 136 := by
    unfold OMA.S_oeis_a182142.Ab
    rw [hM]
    decide
  have abN : OMA.S_oeis_a182142.Ab 172923592 136 := by
    unfold OMA.S_oeis_a182142.Ab
    rw [hN]
    decide
  intro h
  obtain ⟨k, hk⟩ := h 136 9112 172923592 (by decide) abM abN
  have hd : 17 ∣ 2 ^ k := hk ▸ (by decide : 17 ∣ 136)
  exact (by decide : ¬ 17 ∣ 2) ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow hd)
