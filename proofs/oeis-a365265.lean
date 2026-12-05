import OMAStatements.S_oeis_a365265

namespace OMA.A365265Disproof

open OMA.S_oeis_a365265

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ srsRowLen j ∧ srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
    2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs2, hj, this]
  set c := (s - 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hsc1 : 2 * c + 1 ≤ s := by omega
  have hsc2 : s ≤ 2 * c + 2 := by omega
  refine ⟨hc1, ?_, ?_⟩
  · nlinarith only [hs1, hsc1]
  · nlinarith only [hs2, hsc2]

private lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
    (h1 : c * (c + 1) ≤ 2 * j) (h2 : 2 * j < (c + 1) * (c + 2)) :
    srsRowLen j = c := by
  rcases srsRowLen_spec hj with ⟨_, ha, hb⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (srsRowLen j + 1) * (srsRowLen j + 2) ≤ c * (c + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (c + 1) * (c + 2) ≤ srsRowLen j * (srsRowLen j + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma srsLegTail_one {j : ℕ} (hj : 1 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail
  have h : 1 ≤ 1 ∧ 1 * (1 + 1) ≤ 2 * j := by omega
  simp only [h, and_self, ↓reduceIte]
  omega

private lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [if_neg hnot]

private lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hkc (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle, and_self, ↓reduceIte]
  have hnum : 2 * k ≤ 2 * (j + 1) - k * (k + 1) + 2 * k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)

private lemma srsLegTail_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k < srsRowLen j) :
    srsLegTail j (k + 1) < srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle1 : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  have hkle2 : (k + 1) * (k + 1 + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle1, show 1 ≤ k + 1 by omega, hkle2, and_self, ↓reduceIte]
  set A := 2 * (j + 1) - k * (k + 1)
  set A' := 2 * (j + 1) - (k + 1) * (k + 1 + 1)
  have hA' : A' + 2 * (k + 1) = A := by
    have hdiff : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    dsimp only [A, A']
    omega
  have hA2 : 2 ≤ A := by omega
  set q' := (A' + 2 * (k + 1) - 1) / (2 * (k + 1))
  have hq'_mul : q' * (2 * (k + 1)) ≤ A' + 2 * (k + 1) - 1 :=
    Nat.div_mul_le_self _ _
  have hstep : (q' + 1) * (2 * k) ≤ A + 2 * k - 1 := by
    have h1 : q' * (2 * k) * (k + 1) ≤ (A - 1) * k := by
      have : q' * (2 * k) * (k + 1) = q' * (2 * (k + 1)) * k := by ring
      rw [this]
      have h2 : A' + 2 * (k + 1) - 1 = A - 1 := by omega
      rw [h2] at hq'_mul
      exact Nat.mul_le_mul_right k hq'_mul
    have h2 : (A - 1) * k < (A - 1) * (k + 1) := by
      have hA1 : 1 ≤ A - 1 := by omega
      nlinarith only [hA1]
    have h3 : q' * (2 * k) < A - 1 := by nlinarith only [h1, h2]
    have h4 : (q' + 1) * (2 * k) = q' * (2 * k) + 2 * k := by ring
    omega
  have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hstep
  omega

private lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

private lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
    (srsWidthsHalf j).length = j := by
  unfold srsWidthsHalf
  rw [List.length_flatten, List.map_map]
  have htel : ∀ n, n ≤ srsRowLen j →
      ((List.range n).map fun idx =>
        (List.replicate (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1))
          (srsLegWidth j (idx + 1))).length).sum =
      srsLegTail j 1 - srsLegTail j (n + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton, List.length_replicate]
      have hmono1 : srsLegTail j (n + 1 + 1) ≤ srsLegTail j (n + 1) := by
        have := srsLegTail_sub_pos hj (by omega) hn
        omega
      have hmono2 : srsLegTail j (n + 1) ≤ srsLegTail j 1 := by
        clear ih hmono1
        induction n with
        | zero => exact le_rfl
        | succ m ihm =>
          have h1 := srsLegTail_strict_anti hj (by omega) (by omega : m + 1 < srsRowLen j)
          exact le_trans (le_of_lt h1) (ihm (by omega))
      omega
  simp only [Function.comp_def]
  rw [htel (srsRowLen j) le_rfl, srsLegTail_one hj, srsLegTail_succ_rowLen hj, Nat.sub_zero]


/-! ### Part 2: Exact formula for `srsLegWidth` and center-meeting equivalence -/

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  -- Split Icc 1 k into odd and even indices
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · -- Odd sum = (q.divisors.filter (· ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · -- Even sum = (q.divisors.filter (fun e => B * e ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2



private lemma divisors_3969 :
    (3969 : ℕ).divisors =
      {1, 3, 7, 9, 21, 27, 49, 63, 81, 147, 189, 441, 567, 1323, 3969} := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hd81 : ∀ u : ℕ, u ∣ 3 ^ 4 → u = 1 ∨ u = 3 ∨ u = 9 ∨ u = 27 ∨ u = 81 := by
    intro u hu
    rcases (Nat.dvd_prime_pow hp3).mp hu with ⟨i, hi, rfl⟩
    interval_cases i <;> norm_num
  have hd49 : ∀ u : ℕ, u ∣ 7 ^ 2 → u = 1 ∨ u = 7 ∨ u = 49 := by
    intro u hu
    rcases (Nat.dvd_prime_pow hp7).mp hu with ⟨i, hi, rfl⟩
    interval_cases i <;> norm_num
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, and_true]
  constructor
  · intro hd
    have hd' : d ∣ 3 ^ 4 * 7 ^ 2 := by simpa only [show 3 ^ 4 * 7 ^ 2 = 3969 by norm_num] using hd
    rcases Nat.dvd_mul.mp hd' with ⟨a, b, ha, hb, rfl⟩
    rcases hd81 a ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hd49 b hb with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl) <;> decide

theorem main_disproof :
    ¬ ((∀ i s p : ℕ, Odd s → isA365265 (2 ^ (2 * i + 1) * s ^ 2) →
        Nat.Prime p → Odd p → p ∣ s →
        isA365265 (2 ^ (2 * i + 1) * s ^ 2 * p ^ 2)) ∧
      (∀ i s p : ℕ, Odd s → isA365265 (2 ^ (2 * i + 1) * s ^ 2) →
        Nat.Prime p → Odd p → ¬ p ∣ s →
        2 ^ (i + 1) * s < p → p < 2 * (2 ^ (2 * i + 1) * s ^ 2) →
        isA365265 (2 ^ (2 * i + 1) * s ^ 2 * p ^ 2))) := by
  intro hconj_all
  have hconj := hconj_all.1
  -- Counterexample: i = 0, s = 21, p = 3!
  -- a = 2 * 21^2 = 882 ∈ A365265 (single part, diagonal width 1 at c = 41),
  -- yet a * 3^2 = 7938 has diagonal width 3 at c = 125!
  have h882_eq : 2 ^ (2 * 0 + 1) * 21 ^ 2 = 882 := by norm_num
  have h7938_eq : 2 ^ (2 * 0 + 1) * 21 ^ 2 * 3 ^ 2 = 7938 := by norm_num
  have hc882 : srsRowLen 882 = 41 :=
    srsRowLen_eq_of (j := 882) (c := 41) (by omega) (by norm_num) (by norm_num)
  have hc7938 : srsRowLen 7938 = 125 :=
    srsRowLen_eq_of (j := 7938) (c := 125) (by omega) (by norm_num) (by norm_num)
  have h882_pos : ∀ t, 1 ≤ t → t ≤ 41 → 0 < srsLegWidth 882 t := by
    have hdec : ∀ t ∈ Finset.Icc 1 41, 0 < srsLegWidth 882 t := by decide
    intro t ht1 ht2
    exact hdec t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)
  have h882_w41 : srsLegWidth 882 41 = 1 := by decide
  have h882_in : isA365265 (2 ^ (2 * 0 + 1) * 21 ^ 2) := by
    refine ⟨⟨0, 21, ⟨10, by omega⟩, rfl⟩, ?_, ?_⟩
    · rw [h882_eq, hc882]; exact h882_pos
    · rw [h882_eq, hc882]; exact h882_w41
  have hres := hconj 0 21 3 ⟨10, by omega⟩ h882_in (by norm_num) ⟨1, by omega⟩ ⟨7, by norm_num⟩
  have hdiag := hres.2.2
  rw [h7938_eq, hc7938] at hdiag
  have h7938_w125 : srsLegWidth 7938 125 = 3 := by
    have hcard := srsLegWidth_eq_card_sub (j := 7938) (m := 1) (q := 3969) (k := 125)
      ⟨1984, by omega⟩ (by norm_num) (by omega)
    rw [divisors_3969] at hcard
    rw [hcard]; decide
  omega

end OMA.A365265Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365265.main) :=
  OMA.A365265Disproof.main_disproof
