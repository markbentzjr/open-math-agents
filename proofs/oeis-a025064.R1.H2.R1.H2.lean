import OMAReductions.R_oeis_a025064_R1_H2_R1
import Mathlib

-- Step oeis-a025064.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a025064.R1.H2.R1

/-!
Even non-representable numbers above 1848 lie in the two squarefree classes.

Criterion: if `0 < a`, `2a < m`, `m ∣ n + a^2` and `m^2 < n + a^2`, then
`n = ab + bc + ca` with `b = m - a`, `c = (n + a^2)/m - a`, and `a < b < c`.

For even `n > 1848` outside both classes: `n ≡ 4 (mod 8)` uses `(a, m) = (2, 8)`,
`n ≡ 0 (mod 16)` uses `(4, 16)`, and otherwise some odd prime `p = 2v + 1` has
`p^2 ∣ n`, `n = p^2 n'` with `n'` even. If `p^2 < n' + v^2` take `(pv, p^2)`.
Otherwise `p ≥ 5`, `n' + 4 ≤ p^2`, and an odd divisor `m > 1` of `n' + 1` not dividing `p`
(either `n' + 1` itself or its cofactor by `p`) works with `a ≡ ±p (mod m)`;
the remaining case `n' = p - 1` is `(6, p - 3, p^2 - 4p + 6)`.
-/

namespace OMA.A025064Step

open OMA.S_oeis_a025064

theorem crit (n a m : ℕ) (ha : 0 < a) (h2a : 2 * a < m) (hdvd : m ∣ n + a ^ 2)
    (hsq : m ^ 2 < n + a ^ 2) : Representable n := by
  obtain ⟨k, hk⟩ := hdvd
  have hmk : m < k := by
    by_contra h
    push Not at h
    have : m * k ≤ m * m := Nat.mul_le_mul_left m h
    nlinarith
  obtain ⟨b, rfl⟩ : ∃ b, m = a + b := ⟨m - a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = a + c := ⟨k - a, by omega⟩
  refine ⟨a, b, c, ha, by omega, by omega, ?_⟩
  have : n + a ^ 2 = a * b + b * c + a * c + a ^ 2 := by rw [hk]; ring
  omega

theorem step (n p n' m : ℕ) (hn : n = p * p * n') (hm1 : 1 < m) (hmodd : m % 2 = 1)
    (hdvd : m ∣ n' + 1) (hndvd : ¬ m ∣ p) (hsize : m * m < n) : Representable n := by
  obtain ⟨s, hs⟩ := hdvd
  have hr0 : p % m ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hrm : p % m < m := Nat.mod_lt _ (by omega)
  have hpt := Nat.div_add_mod p m
  set r := p % m with hr
  set t := p / m with ht
  by_cases h2r : 2 * r < m
  · apply crit n r m (by omega) h2r
    · have : ((m : ℕ) : ℤ) ∣ ((n + r ^ 2 : ℕ) : ℤ) := by
        refine ⟨p * p * s - t * (m * t + 2 * r), ?_⟩
        have hn' : (n : ℤ) = p * p * n' := by exact_mod_cast hn
        have hs' : (n' : ℤ) + 1 = m * s := by exact_mod_cast hs
        have hpt' : (m : ℤ) * t + r = p := by exact_mod_cast hpt
        push_cast
        linear_combination hn' + (p : ℤ) * p * hs' + ((m : ℤ) * t + r + p) * hpt'
      exact Int.natCast_dvd_natCast.mp this
    · nlinarith
  · obtain ⟨a, ha⟩ : ∃ a, a + r = m := ⟨m - r, by omega⟩
    apply crit n a m (by omega) (by omega)
    · have : ((m : ℕ) : ℤ) ∣ ((n + a ^ 2 : ℕ) : ℤ) := by
        refine ⟨p * p * s - t * (m * t + 2 * r) + m - 2 * r, ?_⟩
        have hn' : (n : ℤ) = p * p * n' := by exact_mod_cast hn
        have hs' : (n' : ℤ) + 1 = m * s := by exact_mod_cast hs
        have hpt' : (m : ℤ) * t + r = p := by exact_mod_cast hpt
        have ha' : (a : ℤ) + r = m := by exact_mod_cast ha
        push_cast
        linear_combination hn' + (p : ℤ) * p * hs' + ((m : ℤ) * t + r + p) * hpt'
          + ((a : ℤ) - r + m) * ha'
      exact Int.natCast_dvd_natCast.mp this
    · nlinarith

theorem oddcase (n p : ℕ) (hn : 1848 < n) (he : n % 2 = 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p * p ∣ n) : Representable n := by
  obtain ⟨n', rfl⟩ := hd
  obtain ⟨v, hv⟩ : ∃ v, p = 2 * v + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨p / 2, by omega⟩
  have hn'e : n' % 2 = 0 := by
    have : Even (p * p * n') := Nat.even_iff.mpr he
    rcases Nat.even_mul.mp this with h | h
    · rcases Nat.even_mul.mp h with h | h <;>
        (rw [Nat.even_iff] at h; omega)
    · exact Nat.even_iff.mp h
  have hn'pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · subst h; simp at hn
    · exact h
  by_cases hA : p * p < n' + v * v
  · apply crit _ (p * v) (p * p)
    · have : 0 < v := by
        rcases Nat.eq_zero_or_pos v with h | h
        · subst h; norm_num at hv; subst hv; exact absurd hp Nat.not_prime_one
        · exact h
      have : 0 < p := hp.pos
      positivity
    · have : 2 * v < p := by omega
      calc 2 * (p * v) = p * (2 * v) := by ring
        _ < p * p := Nat.mul_lt_mul_of_pos_left this hp.pos
    · exact ⟨n' + v * v, by ring⟩
    · have h1 : p * p * (p * p) < p * p * (n' + v * v) :=
        Nat.mul_lt_mul_of_pos_left hA (Nat.mul_pos hp.pos hp.pos)
      calc (p * p) ^ 2 = p * p * (p * p) := by ring
        _ < p * p * (n' + v * v) := h1
        _ = p * p * n' + (p * v) ^ 2 := by ring
  · push Not at hA
    have hv2 : 2 ≤ v := by
      by_contra h
      push Not at h
      interval_cases v
      · subst hv; exact absurd hp Nat.not_prime_one
      · subst hv; omega
    have hB : n' + 4 ≤ p * p := by nlinarith
    by_cases hpd : p ∣ n' + 1
    · obtain ⟨k, hk⟩ := hpd
      have hkp : k < p := by
        have : p * k < p * p := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hkodd : k % 2 = 1 := by
        rcases Nat.even_or_odd k with h | h
        · have : Even (p * k) := Nat.even_mul.mpr (Or.inr h)
          rw [Nat.even_iff] at this; omega
        · exact Nat.odd_iff.mp h
      by_cases hk1 : k = 1
      · subst hk1
        have hn'v : n' = 2 * v := by omega
        subst hn'v
        have hv6 : 6 ≤ v := by
          by_contra h
          push Not at h
          subst hv
          interval_cases v <;> omega
        obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
        subst hv
        refine ⟨6, 2 * u, 4 * u * u + 4 * u + 3, by norm_num, by omega, by nlinarith, by ring⟩
      · apply step _ p n' k rfl (by omega) hkodd ⟨p, by rw [hk]; ring⟩
        · intro h
          rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
        · have : k * k < p * p := Nat.mul_self_lt_mul_self hkp
          have : p * p ≤ p * p * n' := Nat.le_mul_of_pos_right _ hn'pos
          omega
    · apply step _ p n' (n' + 1) rfl (by omega) (by omega) dvd_rfl
      · intro h
        rcases (Nat.dvd_prime hp).mp h with h | h
        · omega
        · exact hpd (h ▸ dvd_rfl)
      · have : (n' + 4) * n' ≤ p * p * n' := Nat.mul_le_mul_right _ hB
        nlinarith

theorem nonsq (x : ℕ) (h : ¬ Squarefree x) : ∃ p, p.Prime ∧ p * p ∣ x := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, hd⟩

theorem main : OMA.R_oeis_a025064_R1_H2_R1.H2 := by
  intro n hn he hnr
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hnr
  have hcases : n % 4 = 2 ∨ n % 8 = 4 ∨ n % 16 = 0 ∨ n % 16 = 8 := by omega
  rcases hcases with h | h | h | h
  · obtain ⟨p, hp, hd⟩ := nonsq n (h1 h)
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hd
      omega
    exact oddcase n p hn he hp hp2 hd
  · exact crit n 2 8 (by norm_num) (by norm_num) ⟨(n + 4) / 8, by omega⟩ (by omega)
  · exact crit n 4 16 (by norm_num) (by norm_num) ⟨(n + 16) / 16, by omega⟩ (by omega)
  · obtain ⟨q, hq⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    obtain ⟨p, hp, hd⟩ := nonsq q (h2 q hq (by omega))
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hd
      omega
    exact oddcase n p hn he hp hp2 (hq ▸ Dvd.dvd.mul_left hd 4)

end OMA.A025064Step

theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R1.H2 := OMA.A025064Step.main
