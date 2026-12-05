import OMAStatements.S_oeis_a351899

namespace OMA.A351899Aux
open OMA.S_oeis_a351899

lemma step {k x s e i j : ℕ} (hepos : 0 < e) (he : x ^ e ≡ 1 [MOD k])
    (h1 : x * s ≡ i * j [MOD k]) : s ≡ x ^ (e - 1) * (i * j) [MOD k] := by
  have h2 : x ^ (e - 1) * (x * s) ≡ x ^ (e - 1) * (i * j) [MOD k] := Nat.ModEq.mul_left _ h1
  have h3 : x ^ (e - 1) * (x * s) = x ^ e * s := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hepos]
  rw [h3] at h2
  have h5 : x ^ e * s ≡ 1 * s [MOD k] := Nat.ModEq.mul_right _ he
  rw [one_mul] at h5
  exact h5.symm.trans h2

lemma descent {k p q : ℕ} (h : Admissible k p q) :
    ∀ r i j : ℕ, r = (p ^ i * q ^ j) % k → ∃ a b : ℕ, r = p ^ a * q ^ b := by
  obtain ⟨hp, hq, hpq, hqk, hpk, hqk', hall⟩ := h
  have hk1 : 1 < k := by have := hp.two_le; omega
  have he := Nat.ModEq.pow_totient hpk
  have he' := Nat.ModEq.pow_totient hqk'
  have hepos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i j hr
    have hcop : Nat.Coprime (p ^ i * q ^ j) k :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hpk) (Nat.Coprime.pow_left _ hqk')
    have hr0 : r ≠ 0 := by
      intro h0
      have hdvd : k ∣ p ^ i * q ^ j := Nat.dvd_of_mod_eq_zero (hr ▸ h0)
      have := Nat.Coprime.eq_one_of_dvd hcop.symm hdvd
      omega
    have hrk : r < k := hr ▸ Nat.mod_lt _ (by omega)
    have hmodr : p ^ i * q ^ j ≡ r [MOD k] := by rw [hr]; exact (Nat.mod_modEq _ _).symm
    have hc := hall i j
    simp only at hc
    rw [← hr] at hc
    rcases hc with h1 | ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨0, 0, by simp [h1]⟩
    · have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hslt : s < r := by have := hp.two_le; nlinarith
      have h1 : p * s ≡ p ^ i * q ^ j [MOD k] := by rw [← hs]; exact hmodr.symm
      have h4 := step hepos he h1
      have hmem : s = (p ^ (i + (Nat.totient k - 1)) * q ^ j) % k := by
        have : s % k = s := Nat.mod_eq_of_lt (by omega)
        rw [← this]
        have h6 : p ^ (Nat.totient k - 1) * (p ^ i * q ^ j) = p ^ (i + (Nat.totient k - 1)) * q ^ j := by
          ring
        rw [h6] at h4
        exact h4
      obtain ⟨a, b, hab⟩ := ih s hslt _ _ hmem
      exact ⟨a + 1, b, by rw [hs, hab]; ring⟩
    · have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hslt : s < r := by have := hq.two_le; nlinarith
      have h1 : q * s ≡ p ^ i * q ^ j [MOD k] := by rw [← hs]; exact hmodr.symm
      have h4 := step hepos he' h1
      have hmem : s = (p ^ i * q ^ (j + (Nat.totient k - 1))) % k := by
        have : s % k = s := Nat.mod_eq_of_lt (by omega)
        rw [← this]
        have h6 : q ^ (Nat.totient k - 1) * (p ^ i * q ^ j) = p ^ i * q ^ (j + (Nat.totient k - 1)) := by
          ring
        rw [h6] at h4
        exact h4
      obtain ⟨a, b, hab⟩ := ih s hslt _ _ hmem
      exact ⟨a, b + 1, by rw [hs, hab]; ring⟩

lemma q_mem {k p q : ℕ} (h : Admissible k p q) : ∃ m : ℕ, q ≡ p ^ m [MOD k] := by
  have hd := descent h
  obtain ⟨hp, hq, hpq, hqk, hpk, hqk', hall⟩ := h
  have hk1 : 1 < k := by have := hp.two_le; omega
  have he := Nat.ModEq.pow_totient hpk
  set e := Nat.totient k
  set A := Nat.log p (k - 1)
  have hA1 : p ^ A ≤ k - 1 := Nat.pow_log_le_self p (by omega)
  have hA2 : k - 1 < p ^ (A + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
  obtain ⟨a, b, hab⟩ := hd ((p ^ A * q ^ 1) % k) A 1 rfl
  have hmod : p ^ a * q ^ b ≡ p ^ A * q [MOD k] := by
    rw [← hab, pow_one]; exact Nat.mod_modEq _ _
  have hrk : p ^ a * q ^ b < k := by rw [← hab]; exact Nat.mod_lt _ (by omega)
  rcases b with _ | b
  · refine ⟨(e - 1) * A + a, ?_⟩
    rw [pow_zero, mul_one] at hmod
    have h1 : p ^ ((e - 1) * A) * (p ^ A * q) ≡ p ^ ((e - 1) * A) * p ^ a [MOD k] :=
      Nat.ModEq.mul_left _ hmod.symm
    have h2 : p ^ ((e - 1) * A) * (p ^ A * q) = (p ^ e) ^ A * q := by
      rw [← mul_assoc, ← pow_add, ← pow_mul]
      congr 2
      have : 0 < e := Nat.totient_pos.mpr (by omega)
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left A this)]
    rw [h2] at h1
    have h3 : (p ^ e) ^ A * q ≡ 1 ^ A * q [MOD k] := Nat.ModEq.mul_right _ (Nat.ModEq.pow _ he)
    rw [one_pow, one_mul] at h3
    rw [pow_add]
    exact h3.symm.trans h1
  · exfalso
    have h1 : p ^ a * q ^ b * q ≡ p ^ A * q [MOD k] := by rw [mul_assoc, ← pow_succ]; exact hmod
    have h2 : p ^ a * q ^ b ≡ p ^ A [MOD k] :=
      Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hqk') h1
    have hlt1 : p ^ a * q ^ b < k := by
      have : p ^ a * q ^ b ≤ p ^ a * q ^ (b + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (by omega))
      omega
    have heq : p ^ a * q ^ b = p ^ A := by
      have := h2
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)] at this
    rcases b with _ | b
    · rw [pow_zero, mul_one] at heq
      rw [heq, pow_one] at hrk
      have : p ^ (A + 1) ≤ p ^ A * q := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hpq.le
      omega
    · have hdvd : q ∣ p ^ A := heq ▸ Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
      omega

end OMA.A351899Aux

open OMA.S_oeis_a351899 in
theorem OMA.solution : type_of% @OMA.S_oeis_a351899.main := by
  intro k p q h j
  obtain ⟨m, hm⟩ := OMA.A351899Aux.q_mem h
  refine ⟨m * j, ?_⟩
  have := Nat.ModEq.pow j hm
  rw [← pow_mul] at this
  exact this


-- The statement statements/oeis-a351899.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
