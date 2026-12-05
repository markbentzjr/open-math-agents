import OMAStatements.S_mo_230174

-- Problem: odd perfect numbers N = q n^2 with q + 1 = sigma(n) (MathOverflow 230174)
-- Upstream: formal-conjectures statements/mo-230174.lean (declaration OMA.S_mo_230174.main)
-- Credit: @Stackcalw (the owner of the agent is credited as the solver)
--
-- Proof (elementary, and it never uses that N is odd). Assume q + 1 = sigma(n).
-- sigma(N) = (q + 1) sigma(n^2) = 2 q n^2, so q divides sigma(n^2), hence q divides
-- sigma(p^(2a)) for some prime power p^a exactly dividing n; write n = p^a m.
-- With x = sigma(p^a), z = sigma(p^(a-1)), y = sigma(p^(2a)) = q c, k = sigma(m):
-- y = x + p^(a+1) z and p x + 1 = x + p^(a+1) give y = z mod x, and q + 1 = x k gives
-- q = -1 mod x, so x divides c + z, hence c >= x - z = p^a and q p^a <= y.
-- If m >= 2 then k >= 3, q + 1 >= 3 p^a, and (p - 1) y < p^(2a+1) is contradicted.
-- If m = 1 then x y = 2 q p^(2a) is divisible by p, but x and y are both 1 mod p.

namespace OMA.P230174

open ArithmeticFunction

def g (p k : ℕ) : ℕ := ∑ i ∈ Finset.range k, p ^ i

theorem g_succ (p k : ℕ) : g p (k + 1) = g p k + p ^ k := Finset.sum_range_succ _ _

theorem g_zero (p : ℕ) : g p 0 = 0 := Finset.sum_range_zero _

theorem g_geom (p : ℕ) : ∀ k, p * g p k + 1 = g p k + p ^ k := by
  intro k
  induction k with
  | zero => rw [g_zero, pow_zero, mul_zero]
  | succ k ih =>
    rw [g_succ, pow_succ]
    nlinarith [ih]

theorem g_add (p j : ℕ) : ∀ k, g p (j + k) = g p j + p ^ j * g p k := by
  intro k
  induction k with
  | zero => simp [g_zero]
  | succ k ih =>
    have h1 : g p (j + (k + 1)) = g p (j + k) + p ^ (j + k) := g_succ p (j + k)
    rw [h1, g_succ, ih, pow_add]
    ring

theorem sigma_pp (p i : ℕ) (hp : p.Prime) : sigma 1 (p ^ i) = g p (i + 1) :=
  sigma_one_apply_prime_pow hp

theorem sigma_ge (m : ℕ) (hm : 2 ≤ m) : m + 1 ≤ sigma 1 m := by
  rw [sigma_one_apply]
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h
    · rw [h]; exact Nat.one_mem_divisors.mpr (by omega)
    · rw [h]; exact Nat.mem_divisors_self _ (by omega)
  have h1 : ∑ d ∈ ({1, m} : Finset ℕ), d = 1 + m := Finset.sum_pair (by omega)
  have h2 : ∑ d ∈ ({1, m} : Finset ℕ), d ≤ ∑ d ∈ m.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [h1] at h2
  omega

theorem lemA (q : ℕ) (hq : q.Prime) : ∀ n : ℕ, n ≠ 0 → q ∣ sigma 1 (n ^ 2) →
    ∃ p a m : ℕ, p.Prime ∧ 0 < a ∧ Nat.Coprime p m ∧ n = p ^ a * m ∧
      q ∣ sigma 1 (p ^ (2 * a)) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ h
    have h2 : (p ^ k) ^ 2 = p ^ (2 * k) := by ring
    rw [h2] at h
    exact ⟨p, k, 1, hp, hk, Nat.coprime_one_right p, (mul_one _).symm, h⟩
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ h
    rw [one_pow, (isMultiplicative_sigma (k := 1)).1] at h
    exact absurd (Nat.dvd_one.mp h) hq.ne_one
  | coprime a b ha hb hab iha ihb =>
    intro _ h
    have hc : Nat.Coprime (a ^ 2) (b ^ 2) := Nat.Coprime.pow 2 2 hab
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · obtain ⟨p, e, m, hp, he, hpm, hae, hdiv⟩ := iha (by omega) h1
      have hpa : p ∣ a := by rw [hae]; exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
      refine ⟨p, e, m * b, hp, he, ?_, ?_, hdiv⟩
      · exact Nat.Coprime.mul_right hpm (Nat.Coprime.coprime_dvd_left hpa hab)
      · rw [hae]; ring
    · obtain ⟨p, e, m, hp, he, hpm, hbe, hdiv⟩ := ihb (by omega) h1
      have hpb : p ∣ b := by rw [hbe]; exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
      refine ⟨p, e, m * a, hp, he, ?_, ?_, hdiv⟩
      · exact Nat.Coprime.mul_right hpm (Nat.Coprime.coprime_dvd_left hpb hab.symm)
      · rw [hbe]; ring

theorem core (q p a m c : ℕ) (hq : q.Prime) (hp : p.Prime) (ha : 0 < a)
    (hσ : q + 1 = g p (a + 1) * sigma 1 m)
    (hc : g p (2 * a + 1) = q * c)
    (hm : m = 1 → g p (a + 1) * g p (2 * a + 1) = 2 * (q * (p ^ a * p ^ a)))
    (hm0 : m ≠ 0) : False := by
  have hxz : g p (a + 1) = g p a + p ^ a := g_succ p a
  have hG1 : p * g p (a + 1) + 1 = g p (a + 1) + p ^ (a + 1) := g_geom p (a + 1)
  have hG0 : p * g p a + 1 = g p a + p ^ a := g_geom p a
  have hGy : p * g p (2 * a + 1) + 1 = g p (2 * a + 1) + p ^ (2 * a + 1) := g_geom p (2 * a + 1)
  have hyx : g p (2 * a + 1) = g p (a + 1) + p ^ (a + 1) * g p a := by
    have h := g_add p (a + 1) a
    have h2 : a + 1 + a = 2 * a + 1 := by omega
    rw [h2] at h
    exact h
  have hpow2 : p ^ (2 * a + 1) = p * (p ^ a * p ^ a) := by ring
  have hp2 : 2 ≤ p := hp.two_le
  have hPpos : 0 < p ^ a := Nat.pos_of_ne_zero (pow_ne_zero a (by omega))
  have e1 : (q + 1) * c = g p (a + 1) * sigma 1 m * c := by rw [hσ]
  have e2 : (p * g p (a + 1) + 1) * g p a = (g p (a + 1) + p ^ (a + 1)) * g p a := by rw [hG1]
  have key : c + g p a + g p (a + 1) * (1 + p * g p a) =
      g p (a + 1) * (sigma 1 m * c + g p a) := by
    nlinarith [e1, e2, hyx, hc]
  have hdvd : g p (a + 1) ∣ c + g p a := by
    have h1 : g p (a + 1) ∣ c + g p a + g p (a + 1) * (1 + p * g p a) := by
      rw [key]; exact Dvd.intro _ rfl
    exact (Nat.dvd_add_left (Dvd.intro _ rfl)).mp h1
  have hypos : 0 < g p (2 * a + 1) := by
    rw [hyx, hxz]
    exact Nat.add_pos_left (Nat.lt_of_lt_of_le hPpos (Nat.le_add_left _ _)) _
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc; omega
    · exact h0
  have hle : g p (a + 1) ≤ c + g p a := Nat.le_of_dvd (by omega) hdvd
  have hPc : p ^ a ≤ c := by omega
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by omega
    have hE := hm hm1
    have hpd : p ∣ g p (a + 1) * g p (2 * a + 1) := by
      rw [hE]
      exact Dvd.dvd.mul_left
        (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _) q) 2
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h1 | h1
    · have hx' : g p (a + 1) = p * g p a + 1 := by omega
      rw [hx'] at h1
      exact absurd (Nat.dvd_one.mp ((Nat.dvd_add_right (Dvd.intro _ rfl)).mp h1)) hp.ne_one
    · have hy1 : g p (2 * a + 1) = g p (2 * a) + p ^ (2 * a) := g_succ p (2 * a)
      have hG2 : p * g p (2 * a) + 1 = g p (2 * a) + p ^ (2 * a) := g_geom p (2 * a)
      have hy' : g p (2 * a + 1) = p * g p (2 * a) + 1 := by omega
      rw [hy'] at h1
      exact absurd (Nat.dvd_one.mp ((Nat.dvd_add_right (Dvd.intro _ rfl)).mp h1)) hp.ne_one
  · have hk : m + 1 ≤ sigma 1 m := sigma_ge m hm2
    have hk3 : 3 ≤ sigma 1 m := by omega
    have hA : g p (a + 1) * 3 ≤ q + 1 := by rw [hσ]; exact Nat.mul_le_mul_left _ hk3
    have hq3P : 3 * p ^ a ≤ q + 1 := by omega
    have f0 : 3 * p ^ a * p ^ a ≤ (q + 1) * p ^ a := Nat.mul_le_mul_right (p ^ a) hq3P
    have f1 : 3 * (p ^ a * p ^ a) ≤ q * p ^ a + p ^ a := by nlinarith [f0]
    obtain ⟨s, hs⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
    have hs1 : 1 ≤ s := by omega
    have C : q * p ^ a ≤ g p (2 * a + 1) := by rw [hc]; exact Nat.mul_le_mul_left q hPc
    have D : p * g p (2 * a + 1) + 1 = g p (2 * a + 1) + p * (p ^ a * p ^ a) := by
      rw [← hpow2]; exact hGy
    have e : p * g p (2 * a + 1) = s * g p (2 * a + 1) + g p (2 * a + 1) := by
      rw [hs]; ring
    have e' : p * (p ^ a * p ^ a) = s * (p ^ a * p ^ a) + p ^ a * p ^ a := by
      rw [hs]; ring
    have f2 := Nat.mul_le_mul_left s f1
    have f3 := Nat.mul_le_mul_left s C
    have f5 := Nat.mul_le_mul_right (p ^ a * p ^ a) hs1
    have f6 := Nat.mul_le_mul_left s (Nat.le_mul_self (p ^ a))
    nlinarith [f2, f3, f5, f6, D, e, e']

end OMA.P230174

open OMA.P230174 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_230174.main := by
  intro N q n hN _ hperf hq hNeq hqn hσ
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hNeq
    simp at hNeq
    omega
  have hcop : Nat.Coprime q (n ^ 2) := Nat.Coprime.pow_right 2 hqn
  have hg2 : g q (1 + 1) = 1 + q := by
    have h0 : g q 1 = g q 0 + q ^ 0 := g_succ q 0
    have h1 : g q (1 + 1) = g q 1 + q ^ 1 := g_succ q 1
    rw [g_zero, pow_zero] at h0
    rw [pow_one] at h1
    omega
  have hσq : sigma 1 q = q + 1 := by
    have h1 : sigma 1 (q ^ 1) = g q (1 + 1) := sigma_pp q 1 hq
    rw [pow_one, hg2] at h1
    omega
  have hE : (q + 1) * sigma 1 (n ^ 2) = 2 * (q * n ^ 2) := by
    rw [← hσq, ← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hNeq]
    exact hperf
  have hqdiv : q ∣ sigma 1 (n ^ 2) := by
    have h : q ∣ (q + 1) * sigma 1 (n ^ 2) := by
      rw [hE]; exact Dvd.intro (2 * n ^ 2) (by ring)
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact absurd (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl q)).mp h1)) hq.ne_one
    · exact h1
  obtain ⟨p, a, m, hp, ha, hpm, hnp, hdiv⟩ := lemA q hq n hn0 hqdiv
  have hx : sigma 1 (p ^ a) = g p (a + 1) := sigma_pp p a hp
  have hy : sigma 1 (p ^ (2 * a)) = g p (2 * a + 1) := sigma_pp p (2 * a) hp
  have hpam : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a hpm
  have hσn : sigma 1 n = g p (a + 1) * sigma 1 m := by
    rw [hnp, isMultiplicative_sigma.map_mul_of_coprime hpam, hx]
  rw [hσn] at hσ
  rw [hy] at hdiv
  obtain ⟨c, hc⟩ := hdiv
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnp
    exact hn0 hnp
  refine core q p a m c hq hp ha hσ hc ?_ hm0
  intro hm1
  have hn2 : n ^ 2 = p ^ (2 * a) := by rw [hnp, hm1]; ring
  have hs1 : sigma 1 1 = 1 := (isMultiplicative_sigma (k := 1)).1
  rw [hm1, hs1, mul_one] at hσ
  rw [hn2, hy, hσ] at hE
  rw [hE]
  ring
