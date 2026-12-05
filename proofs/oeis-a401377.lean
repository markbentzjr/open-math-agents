import OMAStatements.S_oeis_a401377
import Mathlib

namespace OMA.S_oeis_a401377

lemma sigma_sq (p : ℕ) (hp : p.Prime) : (p ^ 2).divisors.sum id = p ^ 2 + p + 1 := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

lemma sigma_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((p * q) ^ 2).divisors.sum id = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
  have hc : Nat.Coprime (p ^ 2) (q ^ 2) := ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  simp only [ArithmeticFunction.sigma_one_apply] at h
  have e : ∀ n : ℕ, n.divisors.sum id = ∑ d ∈ n.divisors, d := fun n => rfl
  rw [mul_pow, e, h, ← e, ← e, sigma_sq p hp, sigma_sq q hq]

lemma no_two_mod_three (l x : ℕ) (hl : l.Prime) (hd : l ∣ x ^ 2 + x + 1) (h2 : l % 3 = 2) :
    False := by
  have := Fact.mk hl
  have h0 : (x : ZMod l) ^ 2 + x + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (x ^ 2 + x + 1) l).mpr hd
    push_cast at this
    exact this
  have h3 : (x : ZMod l) ^ 3 = 1 := by
    have : (x : ZMod l) ^ 3 - 1 = ((x : ZMod l) - 1) * ((x : ZMod l) ^ 2 + x + 1) := by ring
    rw [h0, mul_zero, sub_eq_zero] at this
    exact this
  have hx0 : (x : ZMod l) ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have hl1 := ZMod.pow_card_sub_one_eq_one hx0
  have hg : Nat.gcd 3 (l - 1) = 1 := by
    have : (l - 1) % 3 = 1 := by omega
    rw [Nat.gcd_rec, this]
    rfl
  have hx1 : (x : ZMod l) = 1 := by
    have := pow_gcd_eq_one.mpr ⟨h3, hl1⟩
    rwa [hg, pow_one] at this
  rw [hx1] at h0
  have h33 : ((3 : ℕ) : ZMod l) = 0 := by
    push_cast
    linear_combination h0
  have := (ZMod.natCast_eq_zero_iff 3 l).mp h33
  have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp this
  omega

lemma not_nine (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff (x ^ 2 + x + 1) 9).mpr h
  push_cast at this
  generalize (x : ZMod 9) = y at this
  revert y
  decide

lemma three_dvd (x : ℕ) (h : x % 3 = 1) : 3 ∣ x ^ 2 + x + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  have hx : (x : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod, h]
    rfl
  push_cast
  rw [hx]
  decide

lemma dvd_of_one (n b : ℕ) (_hb : b.Prime) (hn : n ≠ 0) (h : ∀ d, d.Prime → d ∣ n → d = b)
    (hb2 : ¬ b ^ 2 ∣ n) : n ∣ b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = b ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun {d} hd hdn => h d hd hdn)⟩
  have hk : k < 2 := by
    by_contra hk
    exact hb2 (pow_dvd_pow b (by omega))
  interval_cases k <;> simp

lemma dvd_mul_of_primes (n a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hn : n ≠ 0)
    (h : ∀ d, d.Prime → d ∣ n → d = a ∨ d = b) (ha2 : ¬ a ^ 2 ∣ n) (hb2 : ¬ b ^ 2 ∣ n) :
    n ∣ a * b := by
  by_cases hdiv : a ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    have hm0 : m ≠ 0 := by rintro rfl; simp at hn
    have ham : ¬ a ∣ m := fun h' => ha2 (by rw [pow_two]; exact mul_dvd_mul_left a h')
    have : m ∣ b := dvd_of_one m b hb hm0 (fun d hd hdm => by
        rcases h d hd (dvd_mul_of_dvd_right hdm a) with rfl | rfl
        · exact absurd hdm ham
        · rfl) (fun h2 => hb2 (dvd_mul_of_dvd_right h2 a))
    exact mul_dvd_mul_left a this
  · have := dvd_of_one n b hb hn (fun d hd hdn => by
        rcases h d hd hdn with rfl | rfl
        · exact absurd hdn hdiv
        · rfl) hb2
    exact dvd_mul_of_dvd_right this a

lemma not_dvd_sq_add (p : ℕ) (hp : p.Prime) : ¬ p ∣ p ^ 2 + p + 1 := by
  intro h
  have : p ∣ 1 := (Nat.dvd_add_right (by rw [pow_two]; exact dvd_add (dvd_mul_right p p) dvd_rfl)).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end OMA.S_oeis_a401377

open OMA.S_oeis_a401377 in
theorem OMA.solution : type_of% @OMA.S_oeis_a401377.main := by
  intro p q hp hq hpq hgap
  have hq2 : q ≤ 2 * p := by
    obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    by_contra h
    exact hgap r hpr (by omega) hr
  unfold coprimePrimeCount
  rw [sigma_pq p q hp hq hpq.ne]
  have good : ∀ r, r.Prime → r ∣ (p ^ 2 + p + 1) * (q ^ 2 + q + 1) → r ≠ p → r ≠ q →
      r ∈ (((p ^ 2 + p + 1) * (q ^ 2 + q + 1)).primeFactors.filter fun r => ¬ r ∣ (p * q) ^ 2) := by
    intro r hr hd hrp hrq
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hr, hd, by positivity⟩, ?_⟩
    intro h
    have := hr.dvd_of_dvd_pow h
    rcases (Nat.Prime.dvd_mul hr).mp this with h1 | h1
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1)
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1)
  have hp5 : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    by_contra hc
    have : p = 4 := by have := hp.two_le; omega
    subst this; norm_num at hp
  rcases hp5 with rfl | rfl | hp5
  · have : q = 3 := by
      by_contra hc
      have : q = 4 := by omega
      subst this; norm_num at hq
    subst this
    exact Finset.one_lt_card.mpr ⟨7, good 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      13, good 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
  · have : q = 5 := by
      by_contra hc
      have : q = 4 ∨ q = 6 := by omega
      rcases this with rfl | rfl <;> norm_num at hq
    subst this
    exact Finset.one_lt_card.mpr ⟨13, good 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      31, good 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
  set A := p ^ 2 + p + 1 with hA
  set B := q ^ 2 + q + 1 with hB
  by_contra hcon
  have hcon' : ¬ 1 < _ := hcon
  rw [Finset.one_lt_card] at hcon'
  push Not at hcon'
  have hpA : ¬ p ∣ A := not_dvd_sq_add p hp
  have hqB : ¬ q ∣ B := not_dvd_sq_add q hq
  have hA0 : A ≠ 0 := by positivity
  have hB0 : B ≠ 0 := by positivity
  have hAq : q < A := by nlinarith
  have hAq2 : A < q ^ 2 := by nlinarith
  have hq2A : ¬ q ^ 2 ∣ A := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  obtain ⟨r, hr, hrA, hrp, hrq⟩ : ∃ r, r.Prime ∧ r ∣ A ∧ r ≠ p ∧ r ≠ q := by
    by_contra hno
    push Not at hno
    have := dvd_of_one A q hq hA0 (fun d hd hdA => hno d hd hdA (fun h => hpA (h ▸ hdA))) hq2A
    have := Nat.le_of_dvd hq.pos this
    omega
  have hall : ∀ s, s.Prime → s ∣ A * B → s ≠ p → s ≠ q → s = r := fun s hs hsd hsp hsq =>
    hcon' _ (good s hs hsd hsp hsq) _ (good r hr (dvd_mul_of_dvd_left hrA B) hrp hrq)
  have hAqr : ∀ d, d.Prime → d ∣ A → d = q ∨ d = r := by
    intro d hd hdA
    by_cases hdq : d = q
    · exact Or.inl hdq
    · exact Or.inr (hall d hd (dvd_mul_of_dvd_left hdA B) (fun h => hpA (h ▸ hdA)) hdq)
  have hBpr : ∀ d, d.Prime → d ∣ B → d = p ∨ d = r := by
    intro d hd hdB
    by_cases hdp : d = p
    · exact Or.inl hdp
    · exact Or.inr (hall d hd (dvd_mul_of_dvd_right hdB A) hdp (fun h => hqB (h ▸ hdB)))
  by_cases hr3 : r = 3
  · subst hr3
    have h9 : ¬ 3 ^ 2 ∣ A := by norm_num; exact not_nine p
    have := dvd_mul_of_primes A q 3 hq Nat.prime_three hA0 hAqr hq2A h9
    have := Nat.le_of_dvd (Nat.mul_pos hq.pos (by norm_num)) this
    nlinarith
  · have h3 : ¬ 3 ∣ A * B := fun h => hr3 (hall 3 Nat.prime_three h (by omega) (by omega)).symm
    have hp3 : p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h =>
        absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)) (by omega)
      have h1 : p % 3 ≠ 1 := fun h => h3 (dvd_mul_of_dvd_left (three_dvd p h) B)
      omega
    have hq3 : q % 3 = 2 := by
      have h0 : q % 3 ≠ 0 := fun h =>
        absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)) (by omega)
      have h1 : q % 3 ≠ 1 := fun h => h3 (dvd_mul_of_dvd_right (three_dvd q h) A)
      omega
    have hqA : ¬ q ∣ A := fun h => no_two_mod_three q p hq h hq3
    have hpB : ¬ p ∣ B := fun h => no_two_mod_three p q hp h hp3
    obtain ⟨a, ha⟩ : ∃ a, A = r ^ a := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hA0
      (fun {d} hd hdA => (hAqr d hd hdA).resolve_left (fun h => hqA (h ▸ hdA)))⟩
    obtain ⟨b, hb⟩ : ∃ b, B = r ^ b := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hB0
      (fun {d} hd hdB => (hBpr d hd hdB).resolve_left (fun h => hpB (h ▸ hdB)))⟩
    have hr7 : 7 ≤ r := by
      have h1 : r % 3 ≠ 2 := fun h => no_two_mod_three r p hr hrA h
      have h0 : r % 3 ≠ 0 := fun h =>
        hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have h4 : r ≠ 4 := by rintro rfl; norm_num at hr
      have := hr.two_le
      omega
    have hAB : A < B := by nlinarith
    have hab : a < b := by
      rw [ha, hb] at hAB
      exact (Nat.pow_lt_pow_iff_right hr.one_lt).mp hAB
    have hdv : A * r ∣ B := by
      rw [ha, hb, ← pow_succ]
      exact pow_dvd_pow r hab
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hdv
    nlinarith
