import OMAStatements.S_oeis_a059324

theorem OMA.solution : type_of% @OMA.S_oeis_a059324.main := by
  rintro n ⟨-, hc⟩ ⟨p, q, hp, hq, -, h⟩
  have hn : n ≠ 0 := by rintro rfl; exact hc (by norm_num)
  have hq6 : q + 4 = p ^ 2 + 6 * n := by zify; linarith
  have h2 := hp.two_le
  by_cases h3 : 3 ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
    exact hc (by rwa [show 6 * n + 5 = q by omega])
  · by_cases hp2 : p = 2
    · subst hp2
      have := hq.eq_one_or_self_of_dvd 2 ⟨3 * n, by omega⟩
      omega
    · have hm : p ^ 2 % 3 = 1 := by
        rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> simp [Nat.pow_mod, h]
      have := hq.eq_one_or_self_of_dvd 3 (by omega)
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
