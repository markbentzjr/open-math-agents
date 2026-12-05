import OMAStatements.S_oeis_a112730
import Mathlib

namespace OMA.P_oeis_a112730

open OMA.S_oeis_a112730

theorem sigma_ge (p q : ℕ) (hp : 1 < p) (hq : 1 < q) : p * q + p + 1 ≤ sigma (p * q) := by
  have hsub : ({1, p, p * q} : Finset ℕ) ⊆ Nat.divisors (p * q) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have h0 : p * q ≠ 0 := by positivity
    rcases hd with rfl | rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
  have hlt : p < p * q := by nlinarith
  have hs : ∑ d ∈ ({1, p, p * q} : Finset ℕ), d = 1 + (p + p * q) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  unfold sigma
  omega

theorem totient_le (p q : ℕ) (hp : 1 < p) (hq : 1 < q) : Nat.totient (p * q) + q ≤ p * q := by
  rw [Nat.totient_eq_card_coprime]
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range (p * q))
    (fun a => (p * q).Coprime a)
  rw [Finset.card_range] at h1
  have hsub : (Finset.range q).image (fun k => p * k) ⊆
      (Finset.range (p * q)).filter (fun a => ¬ (p * q).Coprime a) := by
    intro a ha
    simp only [Finset.mem_image, Finset.mem_range] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by nlinarith, fun hc => ?_⟩
    have : p ∣ Nat.gcd (p * q) (p * k) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
    rw [hc] at this
    have := Nat.le_of_dvd one_pos this
    omega
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h),
    Finset.card_range] at h2
  omega

/-- A solution is 1 (n = 0), a prime (n = 2) or satisfies the bound with n ≥ 5. -/
theorem key (n x : ℕ) (h : Sol n x) :
    (x = 1 ∧ n = 0) ∨ (x.Prime ∧ n = 2) ∨ (4 * x ≤ (n - 1) ^ 2 ∧ 5 ≤ n) := by
  obtain ⟨hx, he⟩ := h
  by_cases h1 : x = 1
  · subst h1
    left
    simp [sigma] at he
    omega
  by_cases hpr : x.Prime
  · right; left
    refine ⟨hpr, ?_⟩
    have hs : sigma x = x + 1 := by
      unfold sigma
      rw [Nat.Prime.sum_divisors hpr]
    rw [hs, Nat.totient_prime hpr] at he
    have := hpr.two_le
    omega
  · right; right
    have h2 : 2 ≤ x := by omega
    obtain ⟨p, q, hpx, hqx, hpq⟩ := (Nat.not_prime_iff_exists_mul_eq h2).mp hpr
    subst hpq
    have hp : 1 < p := by
      by_contra hh
      have : p = 0 ∨ p = 1 := by omega
      rcases this with rfl | rfl <;> simp at hqx hx
    have hq : 1 < q := by
      by_contra hh
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> simp at hpx hx
    have hs := sigma_ge p q hp hq
    have ht := totient_le p q hp hq
    have hn : p + q + 1 ≤ n := by omega
    refine ⟨?_, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : p + q ≤ m := by omega
    simp only [Nat.add_sub_cancel]
    nlinarith [sq_nonneg (p - q : ℤ), Nat.mul_le_mul hm hm, sq_nonneg (p + q), 
      (by nlinarith [Nat.sub_le p q, Nat.sub_le q p, sq_nonneg ((p:ℤ) - q)] : 4 * (p * q) ≤ (p + q) * (p + q))]

theorem sol_prime (p : ℕ) (hp : p.Prime) : Sol 2 p := by
  refine ⟨hp.pos, ?_⟩
  have hs : sigma p = p + 1 := by
    unfold sigma
    rw [Nat.Prime.sum_divisors hp]
  rw [hs, Nat.totient_prime hp]
  have := hp.two_le
  omega

theorem sol_sq (p : ℕ) (hp : p.Prime) : Sol (2 * p + 1) (p ^ 2) := by
  refine ⟨by have := hp.pos; positivity, ?_⟩
  have hs : sigma (p ^ 2) = 1 + p + p ^ 2 := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow hp]
    simp [Finset.sum_range_succ]
  rw [hs, Nat.totient_prime_pow hp (by norm_num)]
  have := hp.two_le
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  simp
  push_cast
  ring

theorem geom2 (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sol_pow (n : ℕ) : Sol (3 * 2 ^ n - 1) (2 ^ (n + 1)) := by
  refine ⟨by positivity, ?_⟩
  have hs : sigma (2 ^ (n + 1)) + 1 = 2 ^ (n + 2) := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    exact geom2 (n + 2)
  have ht : Nat.totient (2 ^ (n + 1)) = 2 ^ n := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  rw [ht]
  omega

end OMA.P_oeis_a112730

theorem OMA.solution : type_of% @OMA.S_oeis_a112730.main := by
  open OMA.S_oeis_a112730 OMA.P_oeis_a112730 in
  refine ⟨?_, ?_, ?_, sol_prime, ?_, ?_⟩
  · intro n x hn h
    rcases key n x h with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hb, h5⟩
    · omega
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hb
      have hb' : (4 * x : ℚ) ≤ (m : ℚ) ^ 2 := by exact_mod_cast hb
      push_cast
      rw [le_div_iff₀ (by norm_num)]
      linarith
  · exact Nat.infinite_setOf_prime.mono (fun p hp => sol_prime p hp)
  · intro n hn
    refine (Set.finite_Iic ((n - 1) ^ 2 + 1)).subset ?_
    intro x hx
    simp only [Set.mem_Iic]
    rcases key n x hx with ⟨h1, _⟩ | ⟨_, h0⟩ | ⟨hb, _⟩
    · omega
    · omega
    · omega
  · intro p hp
    exact ⟨sol_sq p hp, by omega, _, sol_sq p hp⟩
  · intro n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact ⟨sol_pow n, by omega, _, sol_pow n⟩
