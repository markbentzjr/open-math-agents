import FormalConjectures.Wikipedia.ProthPrime

/-! Proth's primality criterion via quadratic nonresidues and multiplicative order. -/

theorem OMA.solution : type_of% @ProthPrime.proth_primality_criterion := by
  rintro N ⟨k, n, hk, hn, hkn, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN1 : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
  have ht1 : 0 < k * 2 ^ m := Nat.mul_pos hk.pos (by positivity)
  rw [show (k * 2 ^ (m + 1) + 1 - 1) / 2 = k * 2 ^ m by omega]
  generalize hN : k * 2 ^ (m + 1) + 1 = N
  refine ⟨fun hp => ?_, fun ⟨a, ha⟩ => ?_⟩
  · have := Fact.mk hp
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod N)
      (by rw [ZMod.ringChar_zmod_n]; omega)
    have ha0 : a ≠ 0 := fun h => ha (h ▸ .zero)
    have h := ZMod.pow_div_two_eq_neg_one_or_one N ha0
    have h' : a ^ (N / 2) ≠ 1 := fun h1 => ha ((ZMod.euler_criterion N ha0).mpr h1)
    rw [show N / 2 = k * 2 ^ m by omega] at h h'
    exact ⟨a, h.resolve_left h'⟩
  · by_contra hnp
    have hq := Nat.minFac_prime (by omega : N ≠ 1)
    have hqd := Nat.minFac_dvd N
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have := Fact.mk hq
    have : Fact (2 < N.minFac) := ⟨lt_of_le_of_ne hq.two_le fun h => by
      obtain ⟨c, hc⟩ := hqd; rw [← h] at hc; omega⟩
    let c := ZMod.castHom hqd (ZMod N.minFac) a ^ k
    have hc1 : c ^ 2 ^ m = -1 := by
      rw [show c = ZMod.castHom hqd (ZMod N.minFac) a ^ k from rfl,
        ← pow_mul, ← map_pow, ha, map_neg, map_one]
    have hord : orderOf c = 2 ^ (m + 1) :=
      orderOf_eq_prime_pow (by rw [hc1]; exact ZMod.neg_one_ne_one)
        (by rw [pow_succ, pow_mul, hc1]; norm_num)
    have hc0 : c ≠ 0 := fun h => by simp [h, zero_pow (by positivity : 2 ^ m ≠ 0)] at hc1
    have hle : 2 ^ (m + 1) + 1 ≤ N.minFac := by
      have := Nat.le_of_dvd (by have := hq.two_le; omega)
        (hord ▸ ZMod.orderOf_dvd_card_sub_one hc0)
      omega
    nlinarith
