import OMAStatements.S_oeis_a244250

-- Proof of OEIS A244250 conjecture: T(n, n) = A067742(n) for n >= 1.
-- Credit: @CydeWeys

section

open OMA.S_oeis_a244250

private lemma A003056_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ A003056 n ∧ A003056 n * (A003056 n + 1) / 2 ≤ n ∧
      n < (A003056 n + 1) * (A003056 n + 2) / 2 := by
  dsimp [A003056]
  set K := Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n
  have h1 : 1 ≤ K := Nat.le_findGreatest hn (by norm_num; exact hn)
  have hle : K * (K + 1) / 2 ≤ n :=
    Nat.findGreatest_spec (P := fun k => k * (k + 1) / 2 ≤ n) (Nat.zero_le n) (by norm_num)
  have hgt : n < (K + 1) * (K + 2) / 2 := by
    by_contra hnot
    have hle' : (K + 1) * (K + 2) / 2 ≤ n := Nat.le_of_not_lt hnot
    have hbound : K + 1 ≤ (K + 1) * (K + 2) / 2 := by
      have h2 : 2 * (K + 1) ≤ (K + 1) * (K + 2) := by nlinarith
      omega
    have hK1 : K + 1 ≤ K := Nat.le_findGreatest (hbound.trans hle') hle'
    omega
  exact ⟨h1, hle, hgt⟩

private lemma A235791_one (n : ℕ) : A235791 n 1 = (n : ℤ) := by
  dsimp [A235791]
  have h' : ((n : ℚ) + 1) / 1 - (1 + 1) / 2 = ((n : ℤ) : ℚ) := by
    push_cast
    ring
  rw [h', Int.ceil_intCast]

private lemma A235791_antitone (n k : ℕ) (hk : 1 ≤ k) :
    A235791 n (k + 1) ≤ A235791 n k := by
  dsimp [A235791]
  apply Int.ceil_mono
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hk1pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hdiv : ((n : ℚ) + 1) / ((k + 1 : ℕ) : ℚ) ≤ ((n : ℚ) + 1) / (k : ℚ) := by
    apply div_le_div_of_nonneg_left (by positivity) hkpos
    exact_mod_cast Nat.le_succ k
  have hlin : ((k : ℚ) + 1) / 2 ≤ (((k + 1 : ℕ) : ℚ) + 1) / 2 := by
    push_cast
    linarith
  linarith

private lemma A235791_last_zero (n : ℕ) (hn : 1 ≤ n) :
    A235791 n (A003056 n + 1) = 0 := by
  obtain ⟨_, hle, hgt⟩ := A003056_spec n hn
  set K := A003056 n
  dsimp [A235791]
  rw [Int.ceil_eq_iff]
  have h1 : 2 * n + 2 ≤ (K + 1) * (K + 2) := by
    have hmul : 2 * ((K + 1) * (K + 2) / 2) = (K + 1) * (K + 2) := by
      have hev : Even ((K + 1) * (K + 2)) := Nat.even_mul_succ_self (K + 1)
      obtain ⟨m, hm⟩ := hev
      omega
    omega
  have h2 : K * (K + 1) ≤ 2 * n := by
    have hev : Even (K * (K + 1)) := Nat.even_mul_succ_self K
    obtain ⟨m, hm⟩ := hev
    have : K * (K + 1) / 2 = m := by omega
    omega
  have hK1 : (0 : ℚ) < ((K + 1 : ℕ) : ℚ) := by positivity
  have hq1 : ((n : ℚ) + 1) / ((K + 1 : ℕ) : ℚ) - (((K + 1 : ℕ) : ℚ) + 1) / 2 ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ hK1 (by norm_num : (0 : ℚ) < 2)]
    have : ((2 * n + 2 : ℕ) : ℚ) ≤ (((K + 1) * (K + 2) : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at this ⊢
    linarith
  have hq2 : ((0 : ℤ) : ℚ) - 1 < ((n : ℚ) + 1) / ((K + 1 : ℕ) : ℚ) - (((K + 1 : ℕ) : ℚ) + 1) / 2 := by
    have hle_q : ((K * (K + 1) : ℕ) : ℚ) ≤ ((2 * n : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at hle_q ⊢
    rw [lt_sub_iff_add_lt, sub_add_eq_add_sub, lt_div_iff₀ (by linarith : (0 : ℚ) < (K : ℚ) + 1)]
    nlinarith
  exact ⟨hq2, hq1⟩

private lemma A235791_pos_at_K (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ A235791 n (A003056 n) := by
  obtain ⟨hK1, hle, _⟩ := A003056_spec n hn
  set K := A003056 n
  suffices 0 < A235791 n K by omega
  dsimp [A235791]
  rw [Int.ceil_pos, sub_pos]
  have h2 : K * (K + 1) ≤ 2 * n := by
    have hev : Even (K * (K + 1)) := Nat.even_mul_succ_self K
    obtain ⟨m, hm⟩ := hev
    have : K * (K + 1) / 2 = m := by omega
    omega
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK1
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hKpos]
  have hq : ((K * (K + 1) : ℕ) : ℚ) ≤ ((2 * n : ℕ) : ℚ) := by exact_mod_cast h2
  push_cast at hq ⊢
  linarith

private lemma A235791_nonneg (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkK : k ≤ A003056 n + 1) :
    0 ≤ A235791 n k := by
  have hmono : ∀ d : ℕ, A235791 n (k + d) ≤ A235791 n k := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have : A235791 n (k + (d + 1)) ≤ A235791 n (k + d) :=
        A235791_antitone n (k + d) (by omega)
      linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkK
  have h0 : A235791 n (k + d) = 0 := by
    rw [← hd]
    exact A235791_last_zero n hn
  have := hmono d
  linarith

private lemma row_length_and_last (n : ℕ) (hn : 1 ≤ n) :
    (row n).length = n ∧ T n n = A249223 n (A003056 n) := by
  obtain ⟨hK1, _, _⟩ := A003056_spec n hn
  set K := A003056 n
  have hcast : ∀ i : ℕ, i < K →
      ((A237591 n (i + 1) : ℕ) : ℤ) = A235791 n (i + 1) - A235791 n (i + 2) := by
    intro i hi
    dsimp [A237591]
    have hsub : 0 ≤ A235791 n (i + 1) - A235791 n (i + 2) := by
      have := A235791_antitone n (i + 1) (by omega)
      linarith
    exact Int.toNat_of_nonneg hsub
  have hsum_z : (∑ i ∈ Finset.range K, (A237591 n (i + 1) : ℤ)) = (n : ℤ) := by
    have hcongr : ∑ i ∈ Finset.range K, (A237591 n (i + 1) : ℤ) =
        ∑ i ∈ Finset.range K, (A235791 n (i + 1) - A235791 n (i + 2)) :=
      Finset.sum_congr rfl fun i hi => hcast i (Finset.mem_range.mp hi)
    rw [hcongr]
    have htel : ∀ m : ℕ, ∑ i ∈ Finset.range m, (A235791 n (i + 1) - A235791 n (i + 2)) =
        A235791 n 1 - A235791 n (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htel K, A235791_one n, A235791_last_zero n hn, sub_zero]
  have hsum : ∑ i ∈ Finset.range K, A237591 n (i + 1) = n := by
    exact_mod_cast hsum_z
  have hlen : (row n).length = n := by
    dsimp [row]
    rw [List.length_flatMap]
    have hmap_sum : ∀ m : ℕ, (List.map (fun a => (List.replicate (A237591 n (a + 1))
        (A249223 n (a + 1))).length) (List.range m)).sum =
        ∑ i ∈ Finset.range m, A237591 n (i + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.length_replicate, Finset.sum_range_succ, ih]
    rw [hmap_sum K]
    exact hsum
  refine ⟨hlen, ?_⟩
  dsimp [T, row]
  have hrange : List.range K = List.range (K - 1) ++ [K - 1] := by
    have : K = (K - 1) + 1 := by omega
    conv_lhs => rw [this, List.range_succ]
  rw [hrange, List.flatMap_append, List.flatMap_singleton]
  have hidx_eq : (K - 1) + 1 = K := by omega
  set pref := (List.range (K - 1)).flatMap
    (fun i => List.replicate (A237591 n (i + 1)) (A249223 n (i + 1)))
  set tail := List.replicate (A237591 n K) (A249223 n K)
  have htail_len : 1 ≤ tail.length := by
    dsimp [tail]
    rw [List.length_replicate]
    have hdiff : ((A237591 n K : ℕ) : ℤ) = A235791 n K - A235791 n (K + 1) := by
      have h1 := hcast (K - 1) (by omega)
      have hidx2 : (K - 1) + 2 = K + 1 := by omega
      rwa [hidx_eq, hidx2] at h1
    have hpos := A235791_pos_at_K n hn
    have hzero := A235791_last_zero n hn
    exact_mod_cast (by linarith : (1 : ℤ) ≤ (A237591 n K : ℤ))
  have htot_len : pref.length + tail.length = n := by
    have hcat : pref ++ tail = row n := by
      dsimp [pref, tail, row]
      rw [hrange, List.flatMap_append, List.flatMap_singleton, hidx_eq]
    rw [← List.length_append, hcat, hlen]
  have hpref_le : pref.length ≤ n - 1 := by omega
  have hsub_lt : n - 1 - pref.length < tail.length := by omega
  rw [List.getD_eq_getElem?_getD, hidx_eq, List.getElem?_append_right hpref_le]
  change (tail[n - 1 - pref.length]?).getD 0 = A249223 n K
  rw [List.getElem?_eq_getElem hsub_lt]
  dsimp [tail]
  simp

private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

private lemma oddPart_spec (d : ℕ) (hd : 0 < d) :
    0 < oddPart d ∧ Odd (oddPart d) ∧ ∃ a : ℕ, d = 2 ^ a * oddPart d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => omega
    | succ m =>
      unfold oddPart
      by_cases hev : (m + 1) % 2 = 0
      · rw [if_pos hev]
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self hd (by decide)
        have hpos : 0 < (m + 1) / 2 := by omega
        obtain ⟨hp, ho, a, ha⟩ := ih ((m + 1) / 2) hlt hpos
        refine ⟨hp, ho, a + 1, ?_⟩
        calc
          m + 1 = 2 * ((m + 1) / 2) := by omega
          _ = 2 * (2 ^ a * oddPart ((m + 1) / 2)) := by conv_lhs => rw [ha]
          _ = 2 ^ (a + 1) * oddPart ((m + 1) / 2) := by ring
      · rw [if_neg hev]
        refine ⟨hd, ?_, 0, by ring⟩
        exact Nat.odd_iff.mpr (by omega)

private lemma oddPart_two_pow_mul (a u : ℕ) (hu : Odd u) :
    oddPart (2 ^ a * u) = u := by
  induction a with
  | zero =>
    have hu_pos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu_pos
    simp only [pow_zero, one_mul]
    unfold oddPart
    have hmod : (m + 1) % 2 ≠ 0 := by
      have := Nat.odd_iff.mp hu
      omega
    rw [if_neg hmod]
  | succ a ih =>
    have hu_pos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
    have hpos : 0 < 2 ^ (a + 1) * u := by positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hm]
    unfold oddPart
    have heq2 : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by ring
    have hev : (m + 1) % 2 = 0 := by
      rw [← hm, heq2]
      omega
    rw [if_pos hev]
    have hdiv : (m + 1) / 2 = 2 ^ a * u := by
      rw [← hm, heq2]
      omega
    rw [hdiv, ih]

private lemma exists_two_pow_mul_odd (n : ℕ) (hn : 1 ≤ n) :
    ∃ v M : ℕ, Odd M ∧ 1 ≤ M ∧ n = 2 ^ v * M := by
  obtain ⟨hp, ho, v, hv⟩ := oddPart_spec n hn
  exact ⟨v, oddPart n, ho, hp, hv⟩

private lemma A237048_odd_iff (n j : ℕ) (hn : 1 ≤ n) (hodd : Odd j) :
    (j ∈ Finset.Icc 1 (A003056 n) ∧ A237048 n j = 1) ↔
      (j ∈ n.divisors ∧ Odd j ∧ j ^ 2 < 2 * n) := by
  set K := A003056 n
  obtain ⟨k, rfl⟩ := hodd
  have hj_pos : 0 < 2 * k + 1 := by omega
  have hhalf : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
    have h2 : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    rw [h2]
    omega
  constructor
  · rintro ⟨_, h1⟩
    dsimp [A237048] at h1
    by_cases hc : (2 * k + 1) * (2 * k + 1 + 1) / 2 ≤ n ∧
        (2 * k + 1) ∣ n - (2 * k + 1) * (2 * k + 1 + 1) / 2
    · obtain ⟨hle, hdvd⟩ := hc
      rw [hhalf] at hle hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hn_eq : n = (2 * k + 1) * (k + 1 + q) := by
        calc
          n = (2 * k + 1) * (k + 1) + (2 * k + 1) * q := by omega
          _ = (2 * k + 1) * (k + 1 + q) := by ring
      have hdvd_n : 2 * k + 1 ∣ n := ⟨k + 1 + q, hn_eq⟩
      have hsq : (2 * k + 1) ^ 2 < 2 * n := by
        have hlt : 2 * k + 1 < 2 * (k + 1 + q) := by omega
        calc
          (2 * k + 1) ^ 2 = (2 * k + 1) * (2 * k + 1) := by ring
          _ < (2 * k + 1) * (2 * (k + 1 + q)) := Nat.mul_lt_mul_of_pos_left hlt hj_pos
          _ = 2 * n := by rw [hn_eq]; ring
      exact ⟨Nat.mem_divisors.mpr ⟨hdvd_n, by omega⟩, ⟨k, rfl⟩, hsq⟩
    · simp [hc] at h1
  · rintro ⟨hdvd_mem, _, hsq⟩
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdvd_mem
    obtain ⟨q, hq⟩ := hdvd
    have hlt_2q : 2 * k + 1 < 2 * q := by nlinarith
    have hq_ge : k + 1 ≤ q := by omega
    have hle : (2 * k + 1) * (2 * k + 1 + 1) / 2 ≤ n := by
      rw [hhalf, hq]
      exact Nat.mul_le_mul_left (2 * k + 1) hq_ge
    have hdvd_sub : (2 * k + 1) ∣ n - (2 * k + 1) * (2 * k + 1 + 1) / 2 := by
      rw [hhalf, hq]
      refine ⟨q - (k + 1), ?_⟩
      exact (Nat.mul_sub (2 * k + 1) q (k + 1)).symm
    have hj_le_n : 2 * k + 1 ≤ n := Nat.le_of_dvd hn ⟨q, hq⟩
    have hj_le_K : 2 * k + 1 ≤ K := Nat.le_findGreatest hj_le_n hle
    refine ⟨Finset.mem_Icc.mpr ⟨hj_pos, hj_le_K⟩, ?_⟩
    dsimp [A237048]
    rw [if_pos ⟨hle, hdvd_sub⟩]

private lemma A237048_even_iff (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    (2 * t ∈ Finset.Icc 1 (A003056 n) ∧ A237048 n (2 * t) = 1) ↔
      (t ∈ n.divisors ∧ Odd (n / t) ∧ 2 * t ^ 2 < n) := by
  set K := A003056 n
  have hhalf : 2 * t * (2 * t + 1) / 2 = t * (2 * t + 1) := by
    have : 2 * t * (2 * t + 1) = 2 * (t * (2 * t + 1)) := by ring
    omega
  constructor
  · rintro ⟨_, h1⟩
    dsimp [A237048] at h1
    by_cases hc : 2 * t * (2 * t + 1) / 2 ≤ n ∧ 2 * t ∣ n - 2 * t * (2 * t + 1) / 2
    · obtain ⟨hle, hdvd⟩ := hc
      rw [hhalf] at hle hdvd
      obtain ⟨a, ha⟩ := hdvd
      have hn_eq : n = t * (2 * t + 1 + 2 * a) := by
        calc
          n = t * (2 * t + 1) + 2 * t * a := by omega
          _ = t * (2 * t + 1 + 2 * a) := by ring
      have hdvd_t : t ∣ n := ⟨2 * t + 1 + 2 * a, hn_eq⟩
      have hdiv_eq : n / t = 2 * t + 1 + 2 * a := by
        rw [hn_eq, Nat.mul_div_cancel_left _ ht]
      have hodd_q : Odd (n / t) := by
        rw [hdiv_eq]
        exact ⟨t + a, by ring⟩
      have hsq : 2 * t ^ 2 < n := by
        nlinarith [hn_eq]
      exact ⟨Nat.mem_divisors.mpr ⟨hdvd_t, by omega⟩, hodd_q, hsq⟩
    · simp [hc] at h1
  · rintro ⟨hdvd_mem, hodd_q, hsq⟩
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdvd_mem
    obtain ⟨m, hm⟩ := hdvd
    have hm_eq : n / t = m := by rw [hm, Nat.mul_div_cancel_left _ ht]
    rw [hm_eq] at hodd_q
    have hlt_m : 2 * t < m := by nlinarith
    have hm_ge : 2 * t + 1 ≤ m := by
      have := Nat.odd_iff.mp hodd_q
      omega
    obtain ⟨k, hk⟩ := hodd_q
    have ha_eq : m = 2 * t + 1 + 2 * (k - t) := by omega
    have hle : 2 * t * (2 * t + 1) / 2 ≤ n := by
      rw [hhalf, hm]
      exact Nat.mul_le_mul_left t hm_ge
    have hdvd_sub : 2 * t ∣ n - 2 * t * (2 * t + 1) / 2 := by
      rw [hhalf, hm, ha_eq]
      refine ⟨k - t, ?_⟩
      calc
        t * (2 * t + 1 + 2 * (k - t)) - t * (2 * t + 1)
            = (t * (2 * t + 1) + 2 * t * (k - t)) - t * (2 * t + 1) := by ring_nf
        _ = 2 * t * (k - t) := Nat.add_sub_cancel_left _ _
    have h2t_le_n : 2 * t ≤ n := by
      have : 2 * t ≤ m := by omega
      nlinarith [hm]
    have h2t_le_K : 2 * t ≤ K := Nat.le_findGreatest h2t_le_n hle
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, h2t_le_K⟩, ?_⟩
    dsimp [A237048]
    rw [if_pos ⟨hle, hdvd_sub⟩]

private lemma A249223_eq_diff (n : ℕ) (hn : 1 ≤ n) :
    A249223 n (A003056 n) =
      ((n.divisors.filter (fun u => Odd u ∧ u ^ 2 < 2 * n)).card : ℤ) -
      ((n.divisors.filter (fun u => Odd u ∧ 2 * n < u ^ 2)).card : ℤ) := by
  set K := A003056 n
  dsimp [A249223]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) Odd]
  have hodd_sum : (∑ j ∈ (Finset.Icc 1 K).filter Odd, (-1 : ℤ) ^ (j + 1) * (A237048 n j : ℤ)) =
      ((n.divisors.filter (fun u => Odd u ∧ u ^ 2 < 2 * n)).card : ℤ) := by
    have h1 : ∀ j ∈ (Finset.Icc 1 K).filter Odd,
        (-1 : ℤ) ^ (j + 1) * (A237048 n j : ℤ) = if A237048 n j = 1 then 1 else 0 := by
      intro j hj
      have ho : Odd j := (Finset.mem_filter.mp hj).2
      have hev : Even (j + 1) := ho.add_one
      rw [hev.neg_one_pow, one_mul]
      by_cases hc : j * (j + 1) / 2 ≤ n ∧ j ∣ n - j * (j + 1) / 2 <;> simp [A237048, hc]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_boole, Finset.filter_filter]
    congr 2
    ext j
    simp only [Finset.mem_filter]
    by_cases ho : Odd j
    · simp only [ho, true_and]
      have hiff := A237048_odd_iff n j hn ho
      simp only [ho, true_and] at hiff
      dsimp only [K]
      exact hiff
    · simp [ho]
  have heven_sum : (∑ j ∈ (Finset.Icc 1 K).filter (fun j => ¬ Odd j),
        (-1 : ℤ) ^ (j + 1) * (A237048 n j : ℤ)) =
      -((n.divisors.filter (fun u => Odd u ∧ 2 * n < u ^ 2)).card : ℤ) := by
    have h1 : ∀ j ∈ (Finset.Icc 1 K).filter (fun j => ¬ Odd j),
        (-1 : ℤ) ^ (j + 1) * (A237048 n j : ℤ) = -(if A237048 n j = 1 then 1 else 0) := by
      intro j hj
      have hev : Even j := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hj).2
      have ho : Odd (j + 1) := hev.add_odd odd_one
      rw [ho.neg_one_pow]
      by_cases hc : j * (j + 1) / 2 ≤ n ∧ j ∣ n - j * (j + 1) / 2 <;> simp [A237048, hc]
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
    simp only [Finset.sum_boole, Finset.filter_filter]
    congr 1
    norm_cast
    apply Finset.card_bij (fun j _ => n / (j / 2))
    · intro j hj
      obtain ⟨hj_mem, hnot, h1⟩ := Finset.mem_filter.mp hj
      have hev : Even j := Nat.not_odd_iff_even.mp hnot
      obtain ⟨t, ht⟩ := hev
      have hj_eq : j = 2 * t := by omega
      have ht1 : 1 ≤ t := by
        have := (Finset.mem_Icc.mp hj_mem).1
        omega
      have hiff := (A237048_even_iff n t hn ht1).mp ⟨hj_eq ▸ hj_mem, hj_eq ▸ h1⟩
      have hdiv_t : j / 2 = t := by omega
      rw [hdiv_t]
      obtain ⟨hdvd_t, hodd_u, hsq_t⟩ := hiff
      have hdvd_t' : t ∣ n := (Nat.mem_divisors.mp hdvd_t).1
      have hmul : t * (n / t) = n := Nat.mul_div_cancel' hdvd_t'
      have hsq_u : 2 * n < (n / t) ^ 2 := by
        have hlt : 2 * t < n / t := by nlinarith
        nlinarith
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd_t', by omega⟩,
        hodd_u, hsq_u⟩
    · intro j1 hj1 j2 hj2 heq
      obtain ⟨hj1_mem, hnot1, h1_1⟩ := Finset.mem_filter.mp hj1
      obtain ⟨hj2_mem, hnot2, h1_2⟩ := Finset.mem_filter.mp hj2
      obtain ⟨t1, ht1⟩ := Nat.not_odd_iff_even.mp hnot1
      obtain ⟨t2, ht2⟩ := Nat.not_odd_iff_even.mp hnot2
      have hj1_eq : j1 = 2 * t1 := by omega
      have hj2_eq : j2 = 2 * t2 := by omega
      have h1' : 1 ≤ t1 := by have := (Finset.mem_Icc.mp hj1_mem).1; omega
      have h2' : 1 ≤ t2 := by have := (Finset.mem_Icc.mp hj2_mem).1; omega
      have hd1 := (A237048_even_iff n t1 hn h1').mp ⟨hj1_eq ▸ hj1_mem, hj1_eq ▸ h1_1⟩
      have hd2 := (A237048_even_iff n t2 hn h2').mp ⟨hj2_eq ▸ hj2_mem, hj2_eq ▸ h1_2⟩
      have hdiv1 : j1 / 2 = t1 := by omega
      have hdiv2 : j2 / 2 = t2 := by omega
      rw [hdiv1, hdiv2] at heq
      have hmul1 : t1 * (n / t1) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd1.1).1
      have hmul2 : t2 * (n / t2) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd2.1).1
      have hpos_u : 0 < n / t1 := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd1.1).1) h1'
      have ht_eq : t1 = t2 := Nat.eq_of_mul_eq_mul_right hpos_u (by rw [hmul1, heq, hmul2])
      omega
    · intro u hu
      obtain ⟨hu_mem, hodd_u, hsq_u⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu_dvd, _⟩ := Nat.mem_divisors.mp hu_mem
      have hu_pos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd_u)
      set t := n / u
      have hmul : u * t = n := Nat.mul_div_cancel' hu_dvd
      have ht_pos : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hn hu_dvd) hu_pos
      have hsq_t : 2 * t ^ 2 < n := by
        have hlt : 2 * t < u := by nlinarith
        nlinarith
      have ht_dvd : t ∣ n := ⟨u, by rw [mul_comm, hmul]⟩
      have hdiv_t : n / t = u := by
        rw [← hmul, Nat.mul_div_cancel _ ht_pos]
      have hiff := (A237048_even_iff n t hn ht_pos).mpr
        ⟨Nat.mem_divisors.mpr ⟨ht_dvd, by omega⟩, hdiv_t ▸ hodd_u, hsq_t⟩
      refine ⟨2 * t, Finset.mem_filter.mpr ⟨hiff.1, ?_, hiff.2⟩, ?_⟩
      · exact Nat.not_odd_iff_even.mpr ⟨t, by ring⟩
      · rw [show 2 * t / 2 = t by omega, hdiv_t]
  rw [hodd_sum, heven_sum]
  ring

private lemma odd_divisors_eq (n v M : ℕ) (hM : Odd M) (hn_eq : n = 2 ^ v * M) :
    n.divisors.filter Odd = M.divisors := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  ext u
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, ho⟩
    rw [hn_eq] at hdvd
    have hcop : Nat.Coprime u (2 ^ v) := (Nat.coprime_two_right.mpr ho).pow_right v
    exact ⟨hcop.dvd_of_dvd_mul_left hdvd, hM_pos.ne'⟩
  · rintro ⟨hdvd, _⟩
    refine ⟨⟨?_, hn_pos.ne'⟩, ?_⟩
    · rw [hn_eq]
      exact dvd_trans hdvd (dvd_mul_left M (2 ^ v))
    · obtain ⟨k, hk⟩ := hdvd
      by_contra hnot
      have hev : Even u := Nat.not_odd_iff_even.mp hnot
      have hevM : Even M := hk ▸ hev.mul_right k
      exact (Nat.not_odd_iff_even.mpr hevM) hM

private lemma A067742_eq_middle_nat (n : ℕ) (hn : 1 ≤ n) :
    A067742 n = (n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)).card := by
  dsimp [A067742]
  congr 1
  ext d
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have h1 : Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ↔ n ≤ 2 * d ^ 2 := by
    have hle_real : Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ↔ (n : ℝ) / 2 ≤ (d : ℝ) ^ 2 := by
      constructor
      · intro h
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / 2)
        nlinarith [Real.sqrt_nonneg ((n : ℝ) / 2)]
      · intro h
        calc
          Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt h
          _ = (d : ℝ) := Real.sqrt_sq (by positivity)
    rw [hle_real]
    have hcast : ((n : ℝ) / 2 ≤ (d : ℝ) ^ 2) ↔ ((n : ℝ) ≤ 2 * (d : ℝ) ^ 2) := by
      constructor <;> intro h <;> linarith
    rw [hcast]
    exact_mod_cast Iff.rfl
  have h2 : (d : ℝ) < Real.sqrt ((n : ℝ) * 2) ↔ d ^ 2 < 2 * n := by
    have hlt_real : (d : ℝ) < Real.sqrt ((n : ℝ) * 2) ↔ (d : ℝ) ^ 2 < (n : ℝ) * 2 := by
      constructor
      · intro h
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * 2)
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * 2)]
      · intro h
        calc
          (d : ℝ) = Real.sqrt ((d : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < Real.sqrt ((n : ℝ) * 2) := Real.sqrt_lt_sqrt (by positivity) h
    rw [hlt_real]
    have hcast : ((d : ℝ) ^ 2 < (n : ℝ) * 2) ↔ ((d : ℝ) ^ 2 < 2 * (n : ℝ)) := by
      constructor <;> intro h <;> linarith
    rw [hcast]
    exact_mod_cast Iff.rfl
  exact and_congr h1 h2

private lemma diff_eq_A067742 (n : ℕ) (hn : 1 ≤ n) :
    ((n.divisors.filter (fun u => Odd u ∧ u ^ 2 < 2 * n)).card : ℤ) -
      ((n.divisors.filter (fun u => Odd u ∧ 2 * n < u ^ 2)).card : ℤ) = (A067742 n : ℤ) := by
  obtain ⟨v, M, hM, hM1, hn_eq⟩ := exists_two_pow_mul_odd n hn
  have hM_pos : 0 < M := hM1
  have hO := odd_divisors_eq n v M hM hn_eq
  have hfilt_lt : n.divisors.filter (fun u => Odd u ∧ u ^ 2 < 2 * n) =
      M.divisors.filter (fun u => u ^ 2 < 2 * n) := by
    rw [← hO, Finset.filter_filter]
  have hfilt_gt : n.divisors.filter (fun u => Odd u ∧ 2 * n < u ^ 2) =
      M.divisors.filter (fun u => 2 * n < u ^ 2) := by
    rw [← hO, Finset.filter_filter]
  rw [hfilt_lt, hfilt_gt]
  set A := M.divisors.filter (fun u => u ^ 2 < 2 * n)
  set B := M.divisors.filter (fun u => 2 * (2 ^ v * u) ^ 2 < n)
  have hB_card : (M.divisors.filter (fun u => 2 * n < u ^ 2)).card = B.card := by
    apply Finset.card_bij (fun u _ => M / u)
    · intro u hu
      obtain ⟨hu_mem, hsq⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu_dvd, _⟩ := Nat.mem_divisors.mp hu_mem
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd hM_pos
      have hmul : u * (M / u) = M := Nat.mul_div_cancel' hu_dvd
      have hmu_pos : 0 < M / u := Nat.div_pos (Nat.le_of_dvd hM_pos hu_dvd) hu_pos
      have hn_u : u * (2 ^ v * (M / u)) = n := by
        calc
          u * (2 ^ v * (M / u)) = 2 ^ v * (u * (M / u)) := by ring
          _ = 2 ^ v * M := by rw [hmul]
          _ = n := hn_eq.symm
      have hsq_mu : 2 * (2 ^ v * (M / u)) ^ 2 < n := by
        have hlt : 2 * (2 ^ v * (M / u)) < u := by
          have : 2 * n = 2 * (u * (2 ^ v * (M / u))) := by rw [hn_u]
          nlinarith
        have hp : 0 < 2 ^ v * (M / u) := by positivity
        have hlt2 : 2 * (2 ^ v * (M / u)) ^ 2 < u * (2 ^ v * (M / u)) := by nlinarith
        omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hu_dvd, by omega⟩, hsq_mu⟩
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨hu1_mem, _⟩ := Finset.mem_filter.mp hu1
      obtain ⟨hu2_mem, _⟩ := Finset.mem_filter.mp hu2
      have hd1 : u1 ∣ M := (Nat.mem_divisors.mp hu1_mem).1
      have hd2 : u2 ∣ M := (Nat.mem_divisors.mp hu2_mem).1
      have h1_pos : 0 < u1 := Nat.pos_of_dvd_of_pos hd1 hM_pos
      have hm1 : u1 * (M / u1) = M := Nat.mul_div_cancel' hd1
      have hm2 : u2 * (M / u2) = M := Nat.mul_div_cancel' hd2
      have hpos : 0 < M / u1 := Nat.div_pos (Nat.le_of_dvd hM_pos hd1) h1_pos
      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hm1, heq, hm2])
    · intro w hw
      obtain ⟨hw_mem, hsq_w⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw_dvd, _⟩ := Nat.mem_divisors.mp hw_mem
      have hw_pos : 0 < w := Nat.pos_of_dvd_of_pos hw_dvd (by omega)
      have hmul : w * (M / w) = M := Nat.mul_div_cancel' hw_dvd
      have hn_w : (2 ^ v * w) * (M / w) = n := by
        calc
          (2 ^ v * w) * (M / w) = 2 ^ v * (w * (M / w)) := by ring
          _ = 2 ^ v * M := by rw [hmul]
          _ = n := hn_eq.symm
      have hsq_mw : 2 * n < (M / w) ^ 2 := by
        have hpos_vw : 0 < 2 ^ v * w := by positivity
        have h1 : (2 ^ v * w) * (2 * (2 ^ v * w)) < (2 ^ v * w) * (M / w) := by
          calc
            (2 ^ v * w) * (2 * (2 ^ v * w)) = 2 * (2 ^ v * w) ^ 2 := by ring
            _ < n := hsq_w
            _ = (2 ^ v * w) * (M / w) := hn_w.symm
        have hlt : 2 * (2 ^ v * w) < M / w := Nat.lt_of_mul_lt_mul_left h1
        have h2 : 2 * ((2 ^ v * w) * (M / w)) < (M / w) ^ 2 := by nlinarith
        omega
      refine ⟨M / w, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hw_dvd, by omega⟩, hsq_mw⟩, ?_⟩
      exact Nat.div_div_self hw_dvd (by omega)
  have hsub : B ⊆ A := by
    intro u hu
    obtain ⟨hu_mem, hsq⟩ := Finset.mem_filter.mp hu
    have hpow : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    have hle : u ≤ 2 ^ v * u := Nat.le_mul_of_pos_left u hpow
    have hsq_le : u ^ 2 ≤ (2 ^ v * u) ^ 2 := Nat.pow_le_pow_left hle 2
    exact Finset.mem_filter.mpr ⟨hu_mem, by omega⟩
  have hdiff_nat : A.card - B.card = (A \ B).card := by
    have := Finset.card_sdiff (s := B) (t := A)
    rw [Finset.inter_eq_left.mpr hsub] at this
    exact this.symm
  have hcast_diff : (A.card : ℤ) - (B.card : ℤ) = ((A \ B).card : ℤ) := by
    have hle : B.card ≤ A.card := Finset.card_le_card hsub
    omega
  rw [hB_card, hcast_diff, A067742_eq_middle_nat n hn]
  congr 1
  symm
  set W := n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)
  apply Finset.card_bij (fun d _ => oddPart d)
  · intro d hd
    obtain ⟨hd_mem, hlo, hhi⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
    obtain ⟨hu_pos, ho_u, a, ha⟩ := oddPart_spec d hd_pos
    set u := oddPart d
    have hu_dvd_d : u ∣ d := ⟨2 ^ a, by rw [mul_comm, ha]⟩
    have hu_dvd_n : u ∣ n := dvd_trans hu_dvd_d hd_dvd
    have hu_in_O : u ∈ n.divisors.filter Odd :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd_n, by omega⟩, ho_u⟩
    rw [hO] at hu_in_O
    have ha_le : a ≤ v := by
      have h2a_dvd_n : 2 ^ a ∣ 2 ^ v * M := by
        rw [← hn_eq]
        exact dvd_trans ⟨u, ha⟩ hd_dvd
      have hcop : Nat.Coprime (2 ^ a) M := (Nat.coprime_two_left.mpr hM).pow_left a
      have h2a_dvd_2v : 2 ^ a ∣ 2 ^ v := hcop.dvd_of_dvd_mul_right h2a_dvd_n
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2a_dvd_2v
    have hu_le_d : u ≤ d := by
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      nlinarith [ha]
    have hd_le_2vu : d ≤ 2 ^ v * u := by
      have : 2 ^ a ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) ha_le
      nlinarith [ha]
    have hu_sq_lt : u ^ 2 < 2 * n := by
      have : u ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hu_le_d 2
      omega
    have h2vu_ge : n ≤ 2 * (2 ^ v * u) ^ 2 := by
      have : d ^ 2 ≤ (2 ^ v * u) ^ 2 := Nat.pow_le_pow_left hd_le_2vu 2
      omega
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hu_in_O, hu_sq_lt⟩, ?_⟩
    simp only [B, Finset.mem_filter, not_and]
    intro _
    omega
  · intro d1 hd1 d2 hd2 heq
    obtain ⟨hd1_mem, hlo1, hhi1⟩ := Finset.mem_filter.mp hd1
    obtain ⟨hd2_mem, hlo2, hhi2⟩ := Finset.mem_filter.mp hd2
    have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd1_mem).1 hn
    have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd2_mem).1 hn
    obtain ⟨_, _, a1, ha1⟩ := oddPart_spec d1 hd1_pos
    obtain ⟨_, _, a2, ha2⟩ := oddPart_spec d2 hd2_pos
    rw [heq] at ha1
    by_cases hlt : a1 < a2
    · have h2 : 2 * d1 ≤ d2 := by
        have : 2 * 2 ^ a1 ≤ 2 ^ a2 := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) hlt
        nlinarith [ha1, ha2]
      have : 4 * d1 ^ 2 ≤ d2 ^ 2 := by nlinarith
      omega
    · by_cases hgt : a2 < a1
      · have h2 : 2 * d2 ≤ d1 := by
          have : 2 * 2 ^ a2 ≤ 2 ^ a1 := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by decide) hgt
          nlinarith [ha1, ha2]
        have : 4 * d2 ^ 2 ≤ d1 ^ 2 := by nlinarith
        omega
      · have h12 : a1 = a2 := by omega
        calc
          d1 = 2 ^ a1 * oddPart d2 := ha1
          _ = 2 ^ a2 * oddPart d2 := by rw [h12]
          _ = d2 := ha2.symm
  · intro u hu
    obtain ⟨huA, huB⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hu_mem, hu_sq⟩ := Finset.mem_filter.mp huA
    have hu_in_n : u ∈ n.divisors.filter Odd := hO.symm ▸ hu_mem
    have ho_u : Odd u := (Finset.mem_filter.mp hu_in_n).2
    have hu_dvd_M : u ∣ M := (Nat.mem_divisors.mp hu_mem).1
    have hnot_B : n ≤ 2 * (2 ^ v * u) ^ 2 := by
      simp only [B, Finset.mem_filter, not_and] at huB
      exact Nat.le_of_not_lt (huB hu_mem)
    set S := (Finset.range (v + 1)).filter (fun a => (2 ^ a * u) ^ 2 < 2 * n)
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hu_sq⟩
    have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
    set a := S.max' hS_ne
    have ha_mem : a ∈ S := Finset.max'_mem S hS_ne
    have ha_le : a ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1)
    have ha_lt : (2 ^ a * u) ^ 2 < 2 * n := (Finset.mem_filter.mp ha_mem).2
    have ha_ge : n ≤ 2 * (2 ^ a * u) ^ 2 := by
      by_cases hav : a = v
      · simpa [hav] using hnot_B
      · have ha1_le : a + 1 < v + 1 := by omega
        have hnot_in : a + 1 ∉ S := fun h => by
          have := Finset.le_max' S (a + 1) h
          omega
        have ha1_ge : 2 * n ≤ (2 ^ (a + 1) * u) ^ 2 := by
          simp only [S, Finset.mem_filter, Finset.mem_range, ha1_le, true_and] at hnot_in
          exact Nat.le_of_not_lt hnot_in
        have h4 : (2 ^ (a + 1) * u) ^ 2 = 4 * (2 ^ a * u) ^ 2 := by
          rw [pow_succ']
          ring
        omega
    have hd_dvd : 2 ^ a * u ∣ n := by
      rw [hn_eq]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha_le) hu_dvd_M
    refine ⟨2 ^ a * u, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, ha_ge, ha_lt⟩, ?_⟩
    exact oddPart_two_pow_mul a u ho_u

end

open OMA.S_oeis_a244250 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244250.main := by
  intro n hn
  rw [(row_length_and_last n hn).2, A249223_eq_diff n hn, diff_eq_A067742 n hn]
