import OMAStatements.S_oeis_a298856
import Mathlib

namespace OMA.A298856Proof

open OMA.S_oeis_a298856

/-! ### Part 1: First difference of `a240542` in terms of odd divisors -/

/-- Floor-difference identity: `⌊r/k⌋ - ⌊(r-1)/k⌋ = 1` if `k ∣ r`, else `0`. -/
private lemma div_sub_pred_div {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ((r / k : ℕ) : ℤ) - (((r - 1) / k : ℕ) : ℤ) = if k ∣ r then 1 else 0 := by
  by_cases hdvd : k ∣ r
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at hr
      · exact hq
    have h1 : k * q / k = q := Nat.mul_div_right q (by omega)
    have h2 : (k * q - 1) / k = q - 1 := by
      have hsub := Nat.mul_sub_left_distrib k q 1
      have hge : k ≤ k * q := Nat.le_mul_of_pos_right k hq
      have hrew : k * q - 1 = k * (q - 1) + (k - 1) := by omega
      rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [h1, h2]; omega
  · rw [if_neg hdvd]
    have hmod : 0 < r % k := by
      by_contra h0; exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hdiv : (r - 1) / k = r / k := by
      have h1 := Nat.div_add_mod r k
      have h2 : r - 1 = k * (r / k) + (r % k - 1) := by omega
      have hlt : r % k - 1 < k := by have := Nat.mod_lt r (by omega : 0 < k); omega
      rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
    rw [hdiv, sub_self]

/-- Step difference of `a235791 n k` as `n` increments by 1 (`n >= 1`, `k >= 1`). -/
private lemma a235791_diff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (a235791 n k : ℤ) - (a235791 (n - 1) k : ℤ) =
      if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0 := by
  unfold a235791
  rw [if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 0 by omega)]
  set t := k * (k + 1) / 2
  by_cases hlt : n < t
  · rw [if_neg (show ¬(t ≤ n) by omega), if_neg (show ¬(t ≤ n - 1) by omega),
        if_neg (show ¬(t ≤ n ∧ k ∣ n - t) by omega)]
    simp
  · by_cases heq : n = t
    · rw [if_pos (show t ≤ n by omega), if_neg (show ¬(t ≤ n - 1) by omega),
          if_pos (show t ≤ n ∧ k ∣ n - t from ⟨by omega, by rw [heq, Nat.sub_self]; exact dvd_zero k⟩)]
      simp [heq]
    · have hgt : t < n := by omega
      rw [if_pos (show t ≤ n by omega), if_pos (show t ≤ n - 1 by omega)]
      have hsub : n - 1 - t = (n - t) - 1 := by omega
      rw [hsub]
      have hd := div_sub_pred_div (r := n - t) (k := k) (by omega) hk
      by_cases hdvd : k ∣ (n - t)
      · rw [if_pos hdvd] at hd
        rw [if_pos (show t ≤ n ∧ k ∣ n - t from ⟨by omega, hdvd⟩)]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
      · rw [if_neg hdvd] at hd
        rw [if_neg (show ¬(t ≤ n ∧ k ∣ n - t) by tauto)]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith

private lemma a235791_eq_zero_of_lt {n k : ℕ} (hk : n < k) : a235791 n k = 0 := by
  unfold a235791
  by_cases hk0 : k = 0
  · simp [hk0]
  · rw [if_neg hk0, if_neg]
    have h2 : 2 * n < k * (k + 1) := by nlinarith
    have hdiv : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    omega

/-- `a240542 n - a240542 (n - 1)` equals `#{odd k | ...} - #{even k | ...}`. -/
private lemma a240542_diff {n : ℕ} (hn : 1 ≤ n) :
    a240542 n - a240542 (n - 1) =
      ((Finset.Icc 1 n).filter (fun k => k % 2 = 1 ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2))).card -
      ((Finset.Icc 1 n).filter (fun k => k % 2 = 0 ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2))).card := by
  unfold a240542
  have hprev : ∑ k ∈ Finset.Icc 1 (n - 1), (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 (n - 1) k : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 (n - 1) k : ℤ) := by
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), a235791_eq_zero_of_lt (by omega : n - 1 < n)]
    simp
  rw [hprev, ← Finset.sum_sub_distrib]
  have hterm : ∑ k ∈ Finset.Icc 1 n,
      ((if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 n k : ℤ) -
       (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 (n - 1) k : ℤ)) =
      ∑ k ∈ Finset.Icc 1 n,
        ((if k % 2 = 1 ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then (1 : ℤ) else 0) -
         (if k % 2 = 0 ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmul : (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 n k : ℤ) -
        (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 (n - 1) k : ℤ) =
        (if k % 2 = 1 then (1 : ℤ) else -1) * ((a235791 n k : ℤ) - (a235791 (n - 1) k : ℤ)) := by ring
    rw [hmul, a235791_diff hn hk1]
    by_cases hodd : k % 2 = 1
    · have hev : k % 2 ≠ 0 := by omega
      by_cases hc : k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) <;> simp [hodd, hc]
    · have hev : k % 2 = 0 := by omega
      by_cases hc : k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) <;> simp [hev, hc]
  rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp

/-- Odd-index terms in `a240542_diff` are exactly odd divisors `q ∣ n` with `q^2 < 2*n`. -/
private lemma card_odd_eq {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => k % 2 = 1 ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2))).card =
    (n.divisors.filter (fun q => q % 2 = 1 ∧ q * q < 2 * n)).card := by
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hq1, hqn⟩, hodd, htri, hdvd⟩
    have htri_dvd : q ∣ q * (q + 1) / 2 := by
      refine ⟨(q + 1) / 2, ?_⟩
      have hq1_eq : 2 * ((q + 1) / 2) = q + 1 := by omega
      have hmul : q * (q + 1) = 2 * (q * ((q + 1) / 2)) := by nlinarith
      rw [hmul, Nat.mul_div_right _ (by omega)]
    have hq_dvd : q ∣ n := by
      have := dvd_add hdvd htri_dvd
      rwa [Nat.sub_add_cancel htri] at this
    have hsq : q * q < 2 * n := by
      have h2 : 2 ∣ q * (q + 1) := (Nat.even_mul_succ_self q).two_dvd
      have hle : q * (q + 1) ≤ 2 * n := by omega
      nlinarith
    exact ⟨⟨hq_dvd, by omega⟩, hodd, hsq⟩
  · rintro ⟨⟨hq_dvd, _⟩, hodd, hsq⟩
    have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hq_dvd (by omega)
    have hqn : q ≤ n := Nat.le_of_dvd (by omega) hq_dvd
    rcases hq_dvd with ⟨d, hd⟩
    have h2d : q + 1 ≤ 2 * d := by
      have : q * q < 2 * (q * d) := by rwa [← hd]
      have : q < 2 * d := by nlinarith
      omega
    have htri : q * (q + 1) / 2 ≤ n := by
      have hmul : q * (q + 1) ≤ 2 * n := by
        calc q * (q + 1) ≤ q * (2 * d) := Nat.mul_le_mul_left q h2d
          _ = 2 * n := by rw [hd]; ring
      omega
    have htri_dvd : q ∣ q * (q + 1) / 2 := by
      refine ⟨(q + 1) / 2, ?_⟩
      have hq1_eq : 2 * ((q + 1) / 2) = q + 1 := by omega
      have hmul : q * (q + 1) = 2 * (q * ((q + 1) / 2)) := by nlinarith
      rw [hmul, Nat.mul_div_right _ (by omega)]
    have hsub_dvd : q ∣ (n - q * (q + 1) / 2) :=
      Nat.dvd_sub ⟨d, hd⟩ htri_dvd
    exact ⟨⟨hq1, hqn⟩, hodd, htri, hsub_dvd⟩

/-- Even-index terms in `a240542_diff` are in bijection with odd divisors `q ∣ n` with `2*n < q^2`. -/
private lemma card_even_eq {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => k % 2 = 0 ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2))).card =
    (n.divisors.filter (fun q => q % 2 = 1 ∧ 2 * n < q * q)).card := by
  refine Finset.card_bij (fun k _ => n / (k / 2)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn⟩, hev, htri, hdvd⟩
    set m := k / 2
    have hkm : k = 2 * m := by omega
    have hm1 : 1 ≤ m := by omega
    have htri_eq : k * (k + 1) / 2 = m * (2 * m + 1) := by
      rw [hkm]
      have h2 : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
      rw [h2, Nat.mul_div_right _ (by omega)]
    rw [htri_eq] at htri hdvd
    rw [hkm] at hdvd
    rcases hdvd with ⟨r, hr⟩
    have hn_eq : n = m * (2 * r + 2 * m + 1) := by
      have : n = 2 * m * r + m * (2 * m + 1) := by omega
      linarith
    have hq_eq : n / m = 2 * r + 2 * m + 1 := by
      rw [hn_eq, Nat.mul_div_right _ (by omega)]
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨m, by rw [hq_eq, hn_eq]; ring⟩, by omega⟩, by omega, ?_⟩
    rw [hq_eq, hn_eq]
    nlinarith
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hm1 : 1 ≤ k₁ / 2 := by omega
    have hm2 : 1 ≤ k₂ / 2 := by omega
    have hd1 : k₁ / 2 ∣ n := by
      set m := k₁ / 2
      have hkm : k₁ = 2 * m := by omega
      have htri_eq : k₁ * (k₁ + 1) / 2 = m * (2 * m + 1) := by
        rw [hkm]; have h2 : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
        rw [h2, Nat.mul_div_right _ (by omega)]
      have hdvd := hk₁.2.2.2
      rw [htri_eq, hkm] at hdvd
      rcases hdvd with ⟨r, hr⟩
      refine ⟨2 * r + 2 * m + 1, ?_⟩
      have htri := hk₁.2.2.1; rw [htri_eq] at htri
      have : n = 2 * m * r + m * (2 * m + 1) := by omega
      linarith
    have hd2 : k₂ / 2 ∣ n := by
      set m := k₂ / 2
      have hkm : k₂ = 2 * m := by omega
      have htri_eq : k₂ * (k₂ + 1) / 2 = m * (2 * m + 1) := by
        rw [hkm]; have h2 : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
        rw [h2, Nat.mul_div_right _ (by omega)]
      have hdvd := hk₂.2.2.2
      rw [htri_eq, hkm] at hdvd
      rcases hdvd with ⟨r, hr⟩
      refine ⟨2 * r + 2 * m + 1, ?_⟩
      have htri := hk₂.2.2.1; rw [htri_eq] at htri
      have : n = 2 * m * r + m * (2 * m + 1) := by omega
      linarith
    have hmul1 : (k₁ / 2) * (n / (k₁ / 2)) = n := Nat.mul_div_cancel' hd1
    have hmul2 : (k₂ / 2) * (n / (k₂ / 2)) = n := Nat.mul_div_cancel' hd2
    have hqpos : 0 < n / (k₁ / 2) := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hm1
    have hmeq : k₁ / 2 = k₂ / 2 := by
      rw [← heq] at hmul2
      nlinarith
    omega
  · intro q hq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hq
    rcases hq with ⟨⟨hq_dvd, _⟩, hodd, hsq⟩
    rcases hq_dvd with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm; omega
      · exact hm'
    have h2m_lt_q : 2 * m < q := by
      have : 2 * (q * m) < q * q := by rwa [← hm]
      nlinarith
    have h2m1_le_q : 2 * m + 1 ≤ q := by omega
    refine ⟨2 * m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      have htri_eq : (2 * m) * (2 * m + 1) / 2 = m * (2 * m + 1) := by
        have h2 : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
        rw [h2, Nat.mul_div_right _ (by omega)]
      have htri_le : m * (2 * m + 1) ≤ n := by
        calc m * (2 * m + 1) ≤ m * q := Nat.mul_le_mul_left m h2m1_le_q
          _ = n := by rw [hm, mul_comm]
      have h2m_le_n : 2 * m ≤ n := by nlinarith
      refine ⟨⟨by omega, h2m_le_n⟩, by omega, by rwa [htri_eq], ?_⟩
      rw [htri_eq]
      have hev_diff : 2 ∣ (q - (2 * m + 1)) := by omega
      rcases hev_diff with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have hq_eq : q = 2 * r + (2 * m + 1) := by omega
      have hsum : n = m * (2 * m + 1) + 2 * m * r := by rw [hm, hq_eq]; ring
      omega
    · have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv, hm, mul_comm, Nat.mul_div_right _ (by omega)]

/-- Exact criterion for `a240542 n = a240542 (n - 1)`:
writing `n = 2^a * u` with `u` odd, `a240542 n = a240542 (n - 1)` iff there is NO divisor `d ∣ n`
satisfying `n ≤ 2 * d^2 ∧ d^2 < 2 * n`. -/
private lemma a240542_eq_pred_iff_no_middle_divisor {n : ℕ} (hn : 1 ≤ n) :
    a240542 n = a240542 (n - 1) ↔ ∀ d : ℕ, d ∣ n → ¬ (n ≤ 2 * (d * d) ∧ d * d < 2 * n) := by
  have hdiff := a240542_diff hn
  rw [card_odd_eq hn, card_even_eq hn] at hdiff
  -- Factor n = 2^a * u with u odd
  set a := n.factorization 2
  set u := n / 2 ^ a
  have hpow_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ a * u := (Nat.mul_div_cancel' hpow_dvd).symm
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu'
    · rw [hu0, mul_zero] at hn_eq; omega
    · exact hu'
  have hu_odd : u % 2 = 1 := by
    have hnot : ¬ (2 ∣ u) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega
  -- The odd divisors of n are exactly the divisors of u
  have hodd_div : ∀ q : ℕ, (q ∣ n ∧ q % 2 = 1) ↔ q ∣ u := by
    intro q
    constructor
    · rintro ⟨hdvd, hodd⟩
      rw [hn_eq] at hdvd
      have hcop : Nat.Coprime q (2 ^ a) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm.pow_right a
      exact hcop.dvd_of_dvd_mul_left hdvd
    · intro hdvd
      refine ⟨dvd_trans hdvd ⟨2 ^ a, by rw [hn_eq, mul_comm]⟩, ?_⟩
      by_contra hnot
      have h2q : 2 ∣ q := by omega
      have h2u : 2 ∣ u := dvd_trans h2q hdvd
      omega
  -- Partition u.divisors into A = {q | q^2 < 2n} and B = {q | 2n < q^2}
  let A := u.divisors.filter (fun q => q * q < 2 * n)
  let B := u.divisors.filter (fun q => 2 * n < q * q)
  have hA_eq : (n.divisors.filter (fun q => q % 2 = 1 ∧ q * q < 2 * n)).card = A.card := by
    congr 1; ext q
    simp only [Finset.mem_filter, Nat.mem_divisors, A]
    constructor
    · rintro ⟨⟨hd, _⟩, hodd, hlt⟩; exact ⟨⟨(hodd_div q).mp ⟨hd, hodd⟩, by omega⟩, hlt⟩
    · rintro ⟨⟨hd, _⟩, hlt⟩
      have h := (hodd_div q).mpr hd
      exact ⟨⟨h.1, by omega⟩, h.2, hlt⟩
  have hB_eq : (n.divisors.filter (fun q => q % 2 = 1 ∧ 2 * n < q * q)).card = B.card := by
    congr 1; ext q
    simp only [Finset.mem_filter, Nat.mem_divisors, B]
    constructor
    · rintro ⟨⟨hd, _⟩, hodd, hgt⟩; exact ⟨⟨(hodd_div q).mp ⟨hd, hodd⟩, by omega⟩, hgt⟩
    · rintro ⟨⟨hd, _⟩, hgt⟩
      have h := (hodd_div q).mpr hd
      exact ⟨⟨h.1, by omega⟩, h.2, hgt⟩
  -- Map q ↦ u / q injects B into A
  have hB_img : B.image (fun q => u / q) ⊆ A := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    simp only [B, Finset.mem_filter, Nat.mem_divisors] at hq
    simp only [A, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.div_dvd_of_dvd hq.1.1, by omega⟩, ?_⟩
    have hmul : q * (u / q) = u := Nat.mul_div_cancel' hq.1.1
    have hu_le : u ≤ n := by
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      nlinarith
    -- (u/q)^2 * q^2 = u^2 <= n^2 < (2n)^2, while q^2 > 2n, so (u/q)^2 < 2n!
    have hsq : (u / q) * (u / q) * (q * q) = u * u := by
      calc (u / q) * (u / q) * (q * q) = (q * (u / q)) * (q * (u / q)) := by ring
        _ = u * u := by rw [hmul]
    nlinarith
  have hB_inj : Set.InjOn (fun q => u / q) B := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe] at hq₁ hq₂
    simp only [B, Finset.mem_filter, Nat.mem_divisors] at hq₁ hq₂
    have h1 := Nat.mul_div_cancel' hq₁.1.1
    have h2 := Nat.mul_div_cancel' hq₂.1.1
    have hpos : 0 < u / q₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁.1.1)
      (Nat.pos_of_dvd_of_pos hq₁.1.1 (by omega))
    dsimp only at heq; rw [← heq] at h2
    nlinarith
  have hcard_img : (B.image (fun q => u / q)).card = B.card :=
    Finset.card_image_of_injOn hB_inj
  -- Thus a240542 n = a240542 (n - 1) <-> A.card = B.card <-> B.image (u/.) = A
  have heq_iff : a240542 n = a240542 (n - 1) ↔ ∀ r ∈ A, r ∈ B.image (fun q => u / q) := by
    have h1 : a240542 n = a240542 (n - 1) ↔ A.card = B.card := by
      rw [hA_eq, hB_eq] at hdiff
      omega
    rw [h1]
    constructor
    · intro hc r hr
      have hsub := Finset.eq_of_subset_of_card_le hB_img (by omega)
      rwa [hsub]
    · intro hsup
      have hsub : A ⊆ B.image (fun q => u / q) := hsup
      have hle1 : A.card ≤ B.card := by rw [← hcard_img]; exact Finset.card_le_card hsub
      have hle2 : B.card ≤ A.card := by rw [← hcard_img]; exact Finset.card_le_card hB_img
      omega
  -- Now r ∈ B.image (u/.) <-> (u/r)^2 > 2n; so ∀ r ∈ A, r ∈ B.image <-> no r ∣ u with r^2 < 2n ∧ (u/r)^2 < 2n
  have hno_pair : (∀ r ∈ A, r ∈ B.image (fun q => u / q)) ↔
      ∀ r : ℕ, r ∣ u → ¬ (r * r < 2 * n ∧ (u / r) * (u / r) < 2 * n) := by
    constructor
    · intro h r hr ⟨h1, h2⟩
      have hrA : r ∈ A := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr, by omega⟩, h1⟩
      rcases Finset.mem_image.mp (h r hrA) with ⟨q, hqB, hqr⟩
      simp only [B, Finset.mem_filter, Nat.mem_divisors] at hqB
      have hmul : q * r = u := by rw [← hqr]; exact Nat.mul_div_cancel' hqB.1.1
      have hq_eq : u / r = q := by
        rw [← hmul, Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos hr (by omega))]
      rw [hq_eq] at h2
      omega
    · intro h r hrA
      simp only [A, Finset.mem_filter, Nat.mem_divisors] at hrA
      have hnot := h r hrA.1.1
      have hge : 2 * n ≤ (u / r) * (u / r) := by
        by_contra hlt; exact hnot ⟨hrA.2, by omega⟩
      have hne : (u / r) * (u / r) ≠ 2 * n := by
        intro heq
        have hodd_ur : (u / r) % 2 = 1 := by
          have hd : u / r ∣ u := Nat.div_dvd_of_dvd hrA.1.1
          exact ((hodd_div (u / r)).mpr hd).2
        have hodd_sq : ((u / r) * (u / r)) % 2 = 1 := by
          rw [Nat.mul_mod, hodd_ur]
        omega
      refine Finset.mem_image.mpr ⟨u / r, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨Nat.div_dvd_of_dvd hrA.1.1, by omega⟩, by omega⟩
      · exact Nat.div_div_self hrA.1.1 (by omega)
  rw [heq_iff, hno_pair]
  -- Finally, show (∀ r ∣ u, ¬ (r^2 < 2n ∧ (u/r)^2 < 2n)) ↔ (∀ d ∣ n, ¬ (n ≤ 2*d^2 ∧ d^2 < 2n))
  constructor
  · intro h d hd ⟨hlo, hhi⟩
    -- Write d = 2^b * r with r odd, b <= a, r ∣ u
    set b := d.factorization 2
    set r := d / 2 ^ b
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_eq : d = 2 ^ b * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)).symm
    have hr_odd : r % 2 = 1 := by
      have hnot : ¬ (2 ∣ r) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      omega
    have hr_dvd_n : r ∣ n := dvd_trans ⟨2 ^ b, by rw [hd_eq, mul_comm]⟩ hd
    have hr_dvd_u : r ∣ u := (hodd_div r).mp ⟨hr_dvd_n, hr_odd⟩
    have hb_le : b ≤ a := Nat.factorization_le_iff_dvd (by omega) (by omega) |>.mpr hd 2
    have hpow_ge1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have hr_le_d : r ≤ d := by nlinarith
    have hr_sq_lt : r * r < 2 * n := by nlinarith
    -- Also (u / r)^2 < 2 * n because n <= 2 * d^2 = 2 * 2^(2b) * r^2 <= 2 * 2^(2a) * r^2
    -- Wait: 2 * n * r^2 = 2 * 2^a * u * r^2, while (u/r)^2 * r^2 = u^2!
    -- From n <= 2 * d^2 = 2 * 2^(2b) * r^2 <= 2 * 2^(2a) * r^2:
    -- 2^a * u <= 2 * 2^(2a) * r^2 => u <= 2 * 2^a * r^2 => u^2 <= 2 * 2^a * u * r^2 = 2 * n * r^2!
    have h2b_le_2a : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hb_le
    have hd_le : d ≤ 2 ^ a * r := by rw [hd_eq]; exact Nat.mul_le_mul_right r h2b_le_2a
    have hu_le : u ≤ 2 * 2 ^ a * (r * r) := by
      have h1 : 2 ^ a * u ≤ 2 * ((2 ^ a * r) * (2 ^ a * r)) := by
        calc 2 ^ a * u = n := hn_eq.symm
          _ ≤ 2 * (d * d) := hlo
          _ ≤ 2 * ((2 ^ a * r) * (2 ^ a * r)) := by nlinarith
      have h2 : 2 * ((2 ^ a * r) * (2 ^ a * r)) = 2 ^ a * (2 * 2 ^ a * (r * r)) := by ring
      rw [h2] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    have hur_le : (u / r) * (u / r) ≤ 2 * n := by
      have hmul : r * (u / r) = u := Nat.mul_div_cancel' hr_dvd_u
      have hsq : (u / r) * (u / r) * (r * r) = u * u := by
        calc (u / r) * (u / r) * (r * r) = (r * (u / r)) * (r * (u / r)) := by ring
          _ = u * u := by rw [hmul]
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd_u (by omega)
      have hle2 : u * u ≤ 2 * n * (r * r) := by
        calc u * u ≤ (2 * 2 ^ a * (r * r)) * u := Nat.mul_le_mul_right u hu_le
          _ = 2 * (2 ^ a * u) * (r * r) := by ring
          _ = 2 * n * (r * r) := by rw [← hn_eq]
      rw [← hsq] at hle2
      exact Nat.le_of_mul_le_mul_right hle2 (Nat.mul_pos hr_pos hr_pos)
    have hur_ne : (u / r) * (u / r) ≠ 2 * n := by
      intro heq
      have hodd_ur : (u / r) % 2 = 1 := ((hodd_div (u / r)).mpr (Nat.div_dvd_of_dvd hr_dvd_u)).2
      have hodd_sq : ((u / r) * (u / r)) % 2 = 1 := by rw [Nat.mul_mod, hodd_ur]
      omega
    exact h r hr_dvd_u ⟨hr_sq_lt, by omega⟩
  · intro h r hr ⟨h1, h2⟩
    -- Find largest b <= a such that (2^b * r)^2 < 2 * n!
    have hex : ∃ b : ℕ, b ≤ a ∧ (2 ^ b * r) * (2 ^ b * r) < 2 * n :=
      ⟨0, Nat.zero_le a, by simpa using h1⟩
    have hS_ne : ((Finset.range (a + 1)).filter (fun b => (2 ^ b * r) * (2 ^ b * r) < 2 * n)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h1⟩⟩
    set b := ((Finset.range (a + 1)).filter (fun b => (2 ^ b * r) * (2 ^ b * r) < 2 * n)).max' hS_ne
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)
    have hb_le : b ≤ a := by have := Finset.mem_range.mp hb_mem.1; omega
    have hb_lt : (2 ^ b * r) * (2 ^ b * r) < 2 * n := hb_mem.2
    have hd_dvd : 2 ^ b * r ∣ n := by
      rw [hn_eq]
      exact mul_dvd_mul (pow_dvd_pow 2 hb_le) hr
    have hlo : n ≤ 2 * ((2 ^ b * r) * (2 ^ b * r)) := by
      by_cases hba : b = a
      · rw [hba]
        have hmul : r * (u / r) = u := Nat.mul_div_cancel' hr
        have hsq : (u / r) * (u / r) * (r * r) = u * u := by
          calc (u / r) * (u / r) * (r * r) = (r * (u / r)) * (r * (u / r)) := by ring
            _ = u * u := by rw [hmul]
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr (by omega)
        have hu_lt : u * u < 2 * (2 ^ a * u) * (r * r) := by
          rw [← hsq, ← hn_eq]
          exact Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos hr_pos hr_pos)
        have hu_lt' : u < 2 * 2 ^ a * (r * r) := by
          have : u * u < u * (2 * 2 ^ a * (r * r)) := by linarith
          exact Nat.lt_of_mul_lt_mul_left this
        have hle : 2 ^ a * u ≤ 2 ^ a * (2 * 2 ^ a * (r * r)) := Nat.mul_le_mul_left _ (le_of_lt hu_lt')
        rw [← hn_eq] at hle
        linarith
      · -- b < a, so b + 1 <= a is NOT in the filter, meaning (2^(b+1) * r)^2 >= 2 * n!
        have hnot : b + 1 ∉ (Finset.range (a + 1)).filter (fun j => (2 ^ j * r) * (2 ^ j * r) < 2 * n) := by
          intro hmem
          have hle := Finset.le_max' _ (b + 1) hmem
          omega
        simp only [Finset.mem_filter, Finset.mem_range, not_and] at hnot
        have hge : 2 * n ≤ (2 ^ (b + 1) * r) * (2 ^ (b + 1) * r) := by
          have := hnot (by omega); omega
        have hpow : (2 ^ (b + 1) * r) * (2 ^ (b + 1) * r) = 4 * ((2 ^ b * r) * (2 ^ b * r)) := by
          rw [pow_succ]; ring
        rw [hpow] at hge
        omega
    exact h (2 ^ b * r) hd_dvd ⟨hlo, hb_lt⟩

/-! ### Part 2: Properties of `a033676` and `a033677` and equivalence with `IsA298856` -/

private lemma a033676_spec {m : ℕ} (hm : 1 ≤ m) :
    a033676 m ∣ m ∧ a033676 m * a033676 m ≤ m ∧
    ∀ d : ℕ, d ∣ m → d * d ≤ m → d ≤ a033676 m := by
  let S := m.divisors.filter (fun d => d * d ≤ m)
  have h1mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩, by omega⟩
  have hne : S.Nonempty := ⟨1, h1mem⟩
  have hsup_eq : a033676 m = S.max' hne := by
    unfold a033676
    apply le_antisymm
    · exact Finset.sup_le fun d hd => Finset.le_max' S d hd
    · exact Finset.le_sup (f := id) (Finset.max'_mem S hne)
  rw [hsup_eq]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  refine ⟨(Nat.mem_divisors.mp hmem.1).1, hmem.2, fun d hd hsq => ?_⟩
  exact Finset.le_max' S d (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, hsq⟩)

private lemma a033676_mul_a033677 {m : ℕ} (hm : 1 ≤ m) :
    a033676 m * a033677 m = m := by
  unfold a033677
  rw [if_neg (by omega)]
  exact Nat.mul_div_cancel' (a033676_spec hm).1

private lemma a033676_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ a033676 m :=
  Nat.pos_of_dvd_of_pos (a033676_spec hm).1 (by omega)

theorem solve :
    ∀ m : ℕ, 1 ≤ m → (IsA298856 m ↔ 2 * a033676 m = a033677 m - 1) := by
  intro m hm
  unfold IsA298856
  rw [a240542_eq_pred_iff_no_middle_divisor hm]
  constructor
  · rintro ⟨_, ⟨j, hj⟩, hnomid⟩
    -- Check parity of j: if j is odd, j = 2r - 1, then m = r*(2r-1) has middle divisor r!
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hm_eq : m = r * (2 * r + 1) := by
        have : (r + r) * (r + r + 1) = 2 * (r * (2 * r + 1)) := by ring
        omega
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr'
        · simp at hm_eq; omega
        · exact hr'
      -- Show a033676 m = r
      have hr_dvd : r ∣ m := ⟨2 * r + 1, hm_eq⟩
      have hr_sq : r * r ≤ m := by rw [hm_eq]; nlinarith
      have hge : r ≤ a033676 m := (a033676_spec hm).2.2 r hr_dvd hr_sq
      have hle : a033676 m ≤ r := by
        by_contra hgt
        set d := a033676 m
        have hd_gt : r < d := by omega
        have hd_spec := a033676_spec hm
        have hd_sq : d * d ≤ m := hd_spec.2.1
        exact hnomid d hd_spec.1 ⟨by nlinarith, by omega⟩
      have h76 : a033676 m = r := le_antisymm hle hge
      have hmul := a033676_mul_a033677 hm
      have hmul' : r * a033677 m = r * (2 * r + 1) := by
        calc r * a033677 m = a033676 m * a033677 m := by rw [h76]
          _ = m := hmul
          _ = r * (2 * r + 1) := hm_eq
      have h77 : a033677 m = 2 * r + 1 := Nat.eq_of_mul_eq_mul_left (by omega) hmul'
      omega
    · -- j = 2*r + 1 => m = (r + 1) * (2 * r + 1) has middle divisor d = r + 1!
      exfalso
      have hm_eq : m = (r + 1) * (2 * r + 1) := by
        have : (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((r + 1) * (2 * r + 1)) := by ring
        omega
      exact hnomid (r + 1) ⟨2 * r + 1, hm_eq⟩ ⟨by rw [hm_eq]; nlinarith, by rw [hm_eq]; nlinarith⟩
  · intro heq
    set r := a033676 m
    have hr1 : 1 ≤ r := a033676_pos hm
    have h77_pos : 1 ≤ a033677 m := by
      have hmul := a033676_mul_a033677 hm
      rcases Nat.eq_zero_or_pos (a033677 m) with h77_0 | h77'
      · rw [h77_0, mul_zero] at hmul; omega
      · exact h77'
    have h77 : a033677 m = 2 * r + 1 := by omega
    have hm_eq : m = r * (2 * r + 1) := by
      have hmul := a033676_mul_a033677 hm
      rw [h77] at hmul; exact hmul.symm
    refine ⟨hm, ⟨2 * r, ?_⟩, ?_⟩
    · have : 2 * r * (2 * r + 1) = 2 * (r * (2 * r + 1)) := by ring
      omega
    · intro d hd ⟨hlo, hhi⟩
      by_cases hsq : d * d ≤ m
      · have hd_le : d ≤ r := (a033676_spec hm).2.2 d hd hsq
        rw [hm_eq] at hlo
        nlinarith
      · -- d^2 > m => d' = m / d satisfies d'^2 < m, so d' <= r, hence d >= m / r = 2r + 1 => d^2 >= (2r+1)^2 > 2m!
        set d' := m / d
        have hmul : d * d' = m := Nat.mul_div_cancel' hd
        have hd'_dvd : d' ∣ m := ⟨d, by rw [← hmul, mul_comm]⟩
        have hd'_sq : d' * d' ≤ m := by
          have : d' < d := by nlinarith
          nlinarith
        have hd'_le : d' ≤ r := (a033676_spec hm).2.2 d' hd'_dvd hd'_sq
        have hd_ge : 2 * r + 1 ≤ d := by
          rw [hm_eq] at hmul
          nlinarith
        rw [hm_eq] at hhi
        nlinarith

end OMA.A298856Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a298856.main :=
  OMA.A298856Proof.solve
