import OMAStatements.S_mo_283944

private lemma modEq_add_mul (a b k : ℕ) : a + b * k ≡ a [MOD k] := by
  rw [Nat.ModEq, Nat.add_mul_mod_self_right]

private lemma dvd_choose_of_mod_lt {r k A B : ℕ} (hr : r.Prime) (hk : 0 < k) (hBA : B ≤ A)
    (hlt : A % r ^ k < B % r ^ k) : r ∣ Nat.choose A B := by
  let b := max (k + 1) (Nat.log r A + 1)
  have hfac := Nat.factorization_choose hr hBA (by omega : Nat.log r A < b)
  have hmem : k ∈ Finset.filter (fun i => r ^ i ≤ B % r ^ i + (A - B) % r ^ i)
      (Finset.Ico 1 b) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hk, by omega⟩, ?_⟩
    have hadd : A % r ^ k = (B % r ^ k + (A - B) % r ^ k) % r ^ k := by
      conv_lhs => rw [← Nat.add_sub_of_le hBA, Nat.add_mod]
    by_contra! hlt2
    rw [Nat.mod_eq_of_lt hlt2] at hadd
    have hnn : 0 ≤ (A - B) % r ^ k := Nat.zero_le _
    linarith
  have hpos : 0 < (Nat.choose A B).factorization r := by
    rw [hfac]
    exact Finset.card_pos.mpr ⟨k, hmem⟩
  exact Nat.dvd_of_factorization_pos hpos.ne'

private lemma modEq_one_add_mul_pow_prime {r t x : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (ht : 1 ≤ t) :
    (1 + x * r ^ t) ^ r ≡ 1 + x * r ^ (t + 1) [MOD r ^ (t + 2)] := by
  have hbin : (1 + x * r ^ t) ^ r =
      ∑ j ∈ Finset.range (r + 1), (x * r ^ t) ^ j * 1 ^ (r - j) * r.choose j := by
    rw [add_comm 1 (x * r ^ t), add_pow]
    simp only [Nat.cast_id]
  rw [hbin]
  have hrlen : r + 1 = (r - 1) + 2 := by omega
  rw [hrlen, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right]
  change (∑ j ∈ Finset.range (r - 1), (x * r ^ t) ^ (j + 2) * r.choose (j + 2)) +
      (x * r ^ t) ^ 1 * r.choose 1 + 1 ≡ 1 + x * r ^ (t + 1) [MOD r ^ (t + 2)]
  have hsum : r ^ (t + 2) ∣
      ∑ j ∈ Finset.range (r - 1), (x * r ^ t) ^ (j + 2) * r.choose (j + 2) := by
    apply Finset.dvd_sum
    intro j _
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [zero_add]
      have hdvd : r ∣ r.choose 2 := hr.dvd_choose_self (by norm_num) (by omega)
      have hpow : r ^ (t + 2) ∣ r ^ (2 * t) * r := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow r (by omega)
      rw [mul_pow, ← pow_mul]
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      refine dvd_trans hpow ⟨x ^ 2 * c, ?_⟩
      ring
    · have hj3 : 3 ≤ j + 2 := by omega
      have hpow : r ^ (t + 2) ∣ r ^ (t * (j + 2)) := by
        apply Nat.pow_dvd_pow r
        nlinarith
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  obtain ⟨S, hS⟩ := hsum
  rw [hS, pow_one, Nat.choose_one_right]
  have hpow1 : x * r ^ t * r = x * r ^ (t + 1) := by
    rw [pow_succ, mul_assoc]
  rw [hpow1]
  have heq : r ^ (t + 2) * S + x * r ^ (t + 1) + 1 =
      (1 + x * r ^ (t + 1)) + S * r ^ (t + 2) := by ring
  rw [heq]
  exact modEq_add_mul _ _ _

private lemma modEq_pow_lift {r M X Y : ℕ} (_hr : r.Prime) (hM : r ∣ M)
    (hXY : X ≡ Y [MOD M]) : X ^ r ≡ Y ^ r [MOD r * M] := by
  rw [← Int.natCast_modEq_iff] at hXY ⊢
  obtain ⟨d, hd⟩ := Int.ModEq.dvd hXY.symm
  have hX : (X : ℤ) = (Y : ℤ) + d * (M : ℤ) := by linarith
  push_cast
  rw [hX]
  have hbin : ((Y : ℤ) + d * (M : ℤ)) ^ r =
      ∑ j ∈ Finset.range (r + 1), (d * (M : ℤ)) ^ j * (Y : ℤ) ^ (r - j) * (r.choose j : ℤ) := by
    rw [add_comm (Y : ℤ) (d * (M : ℤ)), add_pow]
  rw [hbin, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsum : (r : ℤ) * (M : ℤ) ∣
      ∑ j ∈ Finset.range r, (d * (M : ℤ)) ^ (j + 1) * (Y : ℤ) ^ (r - (j + 1)) * (r.choose (j + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro j _
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      exact ⟨d * (Y : ℤ) ^ (r - 1), by ring⟩
    · have hj2 : 2 ≤ j + 1 := by omega
      have hM2 : (r : ℤ) * (M : ℤ) ∣ (M : ℤ) ^ (j + 1) := by
        obtain ⟨k, hk⟩ := hM
        have hkZ : (M : ℤ) = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
        have hMpow : (M : ℤ) ^ (j + 1) = (M : ℤ) * (M : ℤ) * (M : ℤ) ^ (j - 1) := by
          have : j + 1 = 1 + 1 + (j - 1) := by omega
          rw [this, pow_add, pow_add, pow_one]
        refine ⟨(k : ℤ) * (M : ℤ) ^ (j - 1), ?_⟩
        calc (M : ℤ) ^ (j + 1)
            = (M : ℤ) * (M : ℤ) * (M : ℤ) ^ (j - 1) := hMpow
          _ = (r : ℤ) * (k : ℤ) * (M : ℤ) * (M : ℤ) ^ (j - 1) := by rw [hkZ]
          _ = (r : ℤ) * (M : ℤ) * ((k : ℤ) * (M : ℤ) ^ (j - 1)) := by ring
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hM2 _) _) _
  obtain ⟨S, hS⟩ := hsum
  rw [hS, add_comm]
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨S, by ring⟩)

private lemma modEq_one_add_mul_pow_prime_pow {r a : ℕ} (x : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r)
    (ha : 1 ≤ a) :
    ∀ s : ℕ, (1 + x * r ^ a) ^ (r ^ s) ≡ 1 + x * r ^ (a + s) [MOD r ^ (a + s + 1)]
  | 0 => by simp [Nat.ModEq.refl]
  | s + 1 => by
    have ih := modEq_one_add_mul_pow_prime_pow x hr hr3 ha s
    conv_lhs => rw [pow_succ, pow_mul]
    have hdvd : r ∣ r ^ (a + s + 1) := dvd_pow_self r (by omega)
    have h1 : ((1 + x * r ^ a) ^ (r ^ s)) ^ r ≡ (1 + x * r ^ (a + s)) ^ r [MOD r * r ^ (a + s + 1)] :=
      modEq_pow_lift hr hdvd ih
    have h2 : (1 + x * r ^ (a + s)) ^ r ≡ 1 + x * r ^ (a + s + 1) [MOD r ^ (a + s + 2)] :=
      modEq_one_add_mul_pow_prime hr hr3 (by omega)
    have hpow : r * r ^ (a + s + 1) = r ^ (a + (s + 1) + 1) := by
      rw [← pow_succ', show a + s + 1 + 1 = a + (s + 1) + 1 by omega]
    have hpow2 : r ^ (a + s + 2) = r ^ (a + (s + 1) + 1) := rfl
    rw [hpow] at h1
    rw [hpow2] at h2
    exact h1.trans h2

private lemma modEq_one_add_mul_pow {r t x Z : ℕ} (ht : 1 ≤ t)
    (hZ : Z ≡ 1 + x * r ^ t [MOD r ^ (t + 1)]) :
    ∀ m : ℕ, Z ^ m ≡ 1 + m * x * r ^ t [MOD r ^ (t + 1)]
  | 0 => by simp [Nat.ModEq.refl]
  | m + 1 => by
    have ih := modEq_one_add_mul_pow ht hZ m
    rw [pow_succ]
    have h1 := ih.mul hZ
    have hpow : r ^ (t + 1) ∣ r ^ (2 * t) := Nat.pow_dvd_pow r (by omega)
    obtain ⟨k, hk⟩ := hpow
    have h2 : (1 + m * x * r ^ t) * (1 + x * r ^ t) =
        (1 + (m + 1) * x * r ^ t) + (m * x ^ 2 * k) * r ^ (t + 1) := by
      have : (m * x ^ 2 * k) * r ^ (t + 1) = m * x ^ 2 * (r ^ (t + 1) * k) := by ring
      rw [this, ← hk]
      have : r ^ (2 * t) = r ^ t * r ^ t := by rw [← pow_add, two_mul]
      rw [this]
      ring
    rw [h2] at h1
    exact h1.trans (modEq_add_mul _ _ _)

private lemma modEq_mul_lift {r a c x X m1 : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (ha : 1 ≤ a) (hac : a < c) (hX : X = 1 + x * r ^ a) :
    X ^ (1 + m1 * r ^ (c - a)) ≡ X + m1 * x * r ^ c [MOD r ^ (c + 1)] := by
  have hc1 : 1 ≤ c := by omega
  have hpow : X ^ (r ^ (c - a)) ≡ 1 + x * r ^ c [MOD r ^ (c + 1)] := by
    have h := modEq_one_add_mul_pow_prime_pow x hr hr3 ha (c - a)
    have hca : a + (c - a) = c := by omega
    rw [← hX, hca] at h
    exact h
  have hpow_m1 : (X ^ (r ^ (c - a))) ^ m1 ≡ 1 + m1 * x * r ^ c [MOD r ^ (c + 1)] :=
    modEq_one_add_mul_pow hc1 hpow m1
  have hm_eq : 1 + m1 * r ^ (c - a) = 1 + r ^ (c - a) * m1 := by ring
  conv_lhs => rw [hm_eq, pow_add, pow_one, pow_mul]
  have hmul := Nat.ModEq.mul_left X hpow_m1
  have hpow_ac : r ^ a * r ^ c = r ^ (c + 1) * r ^ (a - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hX_exp : X * (1 + m1 * x * r ^ c) =
      (X + m1 * x * r ^ c) + (m1 * x * x * r ^ (a - 1)) * r ^ (c + 1) := by
    calc X * (1 + m1 * x * r ^ c)
        = X + X * (m1 * x * r ^ c) := by ring
      _ = X + (1 + x * r ^ a) * (m1 * x * r ^ c) := by nth_rw 2 [hX]
      _ = X + m1 * x * r ^ c + m1 * x * x * (r ^ a * r ^ c) := by ring
      _ = (X + m1 * x * r ^ c) + (m1 * x * x * r ^ (a - 1)) * r ^ (c + 1) := by
            rw [hpow_ac]; ring
  rw [hX_exp] at hmul
  exact hmul.trans (modEq_add_mul _ _ _)

private lemma add_mul_mod_eq_mod {r c X x m1 : ℕ} (hr : r.Prime)
    (hdvd : r ∣ X / r ^ c % r + m1 * x) :
    (X + m1 * x * r ^ c) % r ^ (c + 1) = X % r ^ c := by
  have hdiv1 := Nat.div_add_mod X (r ^ c)
  have hdiv2 := Nat.div_add_mod (X / r ^ c) r
  obtain ⟨k, hk⟩ := hdvd
  have hdecomp : X + m1 * x * r ^ c =
      (X / r ^ c / r + k) * r ^ (c + 1) + X % r ^ c := by
    calc X + m1 * x * r ^ c
        = r ^ c * (X / r ^ c) + X % r ^ c + m1 * x * r ^ c := by rw [hdiv1]
      _ = r ^ c * (r * (X / r ^ c / r) + X / r ^ c % r) + m1 * x * r ^ c + X % r ^ c := by
            rw [hdiv2]; ring
      _ = (X / r ^ c / r) * (r ^ c * r) + (X / r ^ c % r + m1 * x) * r ^ c + X % r ^ c := by
            ring
      _ = (X / r ^ c / r) * r ^ (c + 1) + (r * k) * r ^ c + X % r ^ c := by
            rw [← pow_succ, hk]
      _ = (X / r ^ c / r + k) * r ^ (c + 1) + X % r ^ c := by
            rw [pow_succ]; ring
  rw [hdecomp, Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt X (pow_pos hr.pos c))
    (Nat.pow_lt_pow_right hr.one_lt (Nat.lt_succ_self c)))

private lemma modEq_add_pow_of_dvd {r c : ℕ} (B D : ℕ) (hc : 1 ≤ c) (hD : r ^ c ∣ D) :
    ∀ m : ℕ, (B + D) ^ m ≡ B ^ m + m * B ^ (m - 1) * D [MOD r ^ (c + 1)]
  | 0 => by simp [Nat.ModEq.refl]
  | m + 1 => by
    have ih := modEq_add_pow_of_dvd B D hc hD m
    rw [pow_succ]
    have h1 : (B + D) ^ m * (B + D) ≡ (B ^ m + m * B ^ (m - 1) * D) * (B + D) [MOD r ^ (c + 1)] :=
      ih.mul_right (B + D)
    have hD2 : r ^ (c + 1) ∣ D * D := by
      have hpow : r ^ (c + 1) ∣ r ^ c * r ^ c := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow r (by omega)
      exact dvd_trans hpow (mul_dvd_mul hD hD)
    obtain ⟨k, hk⟩ := hD2
    have hterm : (B ^ m + m * B ^ (m - 1) * D) * (B + D) =
        (B ^ (m + 1) + (m + 1) * B ^ (m + 1 - 1) * D) + (m * B ^ (m - 1) * k) * r ^ (c + 1) := by
      cases m with
      | zero =>
        simp only [pow_zero, zero_mul, add_zero, zero_add, one_mul]
        ring
      | succ m' =>
        have hBm : B ^ m' * B = B ^ (m' + 1) := by rw [pow_succ]
        have heq1 : B ^ (m' + 1) * D + (m' + 1) * B ^ m' * D * B =
            (m' + 1 + 1) * B ^ (m' + 1) * D := by
          calc B ^ (m' + 1) * D + (m' + 1) * B ^ m' * D * B
              = B ^ (m' + 1) * D + (m' + 1) * (B ^ m' * B) * D := by ring
            _ = B ^ (m' + 1) * D + (m' + 1) * B ^ (m' + 1) * D := by rw [hBm]
            _ = (m' + 1 + 1) * B ^ (m' + 1) * D := by ring
        have hDD : (m' + 1) * B ^ m' * D * D = ((m' + 1) * B ^ m' * k) * r ^ (c + 1) := by
          calc (m' + 1) * B ^ m' * D * D = (m' + 1) * B ^ m' * (D * D) := by ring
            _ = (m' + 1) * B ^ m' * (r ^ (c + 1) * k) := by rw [hk]
            _ = ((m' + 1) * B ^ m' * k) * r ^ (c + 1) := by ring
        simp only [Nat.add_sub_cancel]
        calc (B ^ (m' + 1) + (m' + 1) * B ^ m' * D) * (B + D)
            = B ^ (m' + 1) * B + (B ^ (m' + 1) * D + (m' + 1) * B ^ m' * D * B) +
                (m' + 1) * B ^ m' * D * D := by ring
          _ = B ^ (m' + 1 + 1) + (m' + 1 + 1) * B ^ (m' + 1) * D +
                ((m' + 1) * B ^ m' * k) * r ^ (c + 1) := by rw [← pow_succ, heq1, hDD]
    rw [hterm] at h1
    exact h1.trans (modEq_add_mul _ _ _)

private lemma exists_mul_add_dvd {r : ℕ} (hr : r.Prime) (u d : ℕ) (hu : ¬ r ∣ u) :
    ∃ m < r, r ∣ d + m * u := by
  have : Fact r.Prime := ⟨hr⟩
  have hu0 : (u : ZMod r) ≠ 0 := by
    intro h
    exact hu ((ZMod.natCast_eq_zero_iff u r).mp h)
  let z : ZMod r := -(d : ZMod r) * (u : ZMod r)⁻¹
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp [z, mul_assoc, inv_mul_cancel₀ hu0]

private lemma exists_pos_mul_mod {r : ℕ} (hr : r.Prime) (u : ℕ) (hu : ¬ r ∣ u) :
    ∃ m, 0 < m ∧ m < r ∧ m * u % r = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hu0 : (u : ZMod r) ≠ 0 := by
    intro h
    exact hu ((ZMod.natCast_eq_zero_iff u r).mp h)
  let z : ZMod r := (u : ZMod r)⁻¹
  have hm_eq : (z.val : ZMod r) = z := ZMod.natCast_zmod_val z
  have hmul : ((z.val * u : ℕ) : ZMod r) = (1 : ZMod r) := by
    push_cast
    rw [hm_eq]
    exact inv_mul_cancel₀ hu0
  have hmod : z.val * u ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ r).mp (by simpa using hmul)
  have hmod_eq : z.val * u % r = 1 := by
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hr.one_lt] at hmod
  have hzpos : 0 < z.val := by
    by_contra! h0
    have hz0 : z.val = 0 := by omega
    rw [hz0, zero_mul, Nat.zero_mod] at hmod_eq
    omega
  exact ⟨z.val, hzpos, ZMod.val_lt z, hmod_eq⟩

private lemma fermat_pow_sub_one {p r : ℕ} (hr : r.Prime) (hp0 : 0 < p) (hpr : p < r) :
    r ∣ p ^ (r - 1) - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hpZ : (p : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff p r).mp h
    exact absurd (Nat.le_of_dvd hp0 hd) (not_le_of_gt hpr)
  have hflt : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hpZ
  have h1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ hp0
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  push_cast
  rw [hflt, sub_self]

private lemma factorization_split {n r : ℕ} (hr : r.Prime) (hn0 : n ≠ 0) (hrn : r ∣ n) :
    ∃ a u, 1 ≤ a ∧ ¬ r ∣ u ∧ n = u * r ^ a := by
  let a := n.factorization r
  have ha1 : 1 ≤ a := (hr.pow_dvd_iff_le_factorization hn0).mp (by simpa using hrn)
  have hdvd : r ^ a ∣ n := (hr.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hndvd : ¬ r ^ (a + 1) ∣ n := by
    rw [hr.pow_dvd_iff_le_factorization hn0]
    omega
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨a, u, ha1, ?_, by rw [hu, mul_comm]⟩
  intro hru
  apply hndvd
  obtain ⟨w, hw⟩ := hru
  rw [hu, hw, pow_succ]
  exact ⟨w, by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_283944.main := by
  intro p q r hr hrp hpq hq1
  have hr3 : 3 ≤ r := by omega
  have hr_sub_pos : 0 < r - 1 := by omega
  let A := p ^ (r - 1)
  let B := q ^ (r - 1)
  have hBA : B < A := Nat.pow_lt_pow_left hpq hr_sub_pos.ne'
  have hB1 : 1 < B := Nat.one_lt_pow hr_sub_pos.ne' hq1
  have hA1 : 1 < A := lt_trans hB1 hBA
  have hdvdA : r ∣ A - 1 := fermat_pow_sub_one hr (by omega) hrp
  have hdvdB : r ∣ B - 1 := fermat_pow_sub_one hr (by omega) (lt_trans hpq hrp)
  obtain ⟨a, u, ha1, hru, hAu⟩ := factorization_split hr (by omega) hdvdA
  obtain ⟨b, v, hb1, hrv, hBv⟩ := factorization_split hr (by omega) hdvdB
  have hA_eq : A = 1 + u * r ^ a := by omega
  have hB_eq : B = 1 + v * r ^ b := by omega
  have hfinish : ∀ n k : ℕ, 0 < n → 0 < k → p ^ n % r ^ k < q ^ n % r ^ k →
      ∃ n : ℕ, 0 < n ∧ r ∣ Nat.choose (p ^ n) (q ^ n) := by
    intro n k hn hk hlt
    exact ⟨n, hn, dvd_choose_of_mod_lt hr hk (Nat.pow_le_pow_left hpq.le n) hlt⟩
  rcases lt_trichotomy b a with hba | rfl | hab
  · -- Case 1: b < a. Take n = r - 1, k = b + 1.
    refine hfinish (r - 1) (b + 1) hr_sub_pos (by omega) ?_
    change A % r ^ (b + 1) < B % r ^ (b + 1)
    have hAmod : A % r ^ (b + 1) = 1 := by
      have hdvd : r ^ (b + 1) ∣ u * r ^ a :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow r (by omega)) u
      obtain ⟨t, ht⟩ := hdvd
      rw [hA_eq, ht, mul_comm (r ^ (b + 1)) t, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hr.one_lt)
    have hBmod : B % r ^ (b + 1) = 1 + (v % r) * r ^ b := by
      have hdecomp : 1 + v * r ^ b = (1 + (v % r) * r ^ b) + r ^ (b + 1) * (v / r) := by
        have hvm := Nat.div_add_mod v r
        calc 1 + v * r ^ b = 1 + (r * (v / r) + v % r) * r ^ b := by rw [hvm]
          _ = 1 + (v % r) * r ^ b + r * r ^ b * (v / r) := by ring
          _ = (1 + (v % r) * r ^ b) + r ^ (b + 1) * (v / r) := by rw [← pow_succ']
      rw [hB_eq, hdecomp, mul_comm (r ^ (b + 1)) _, Nat.add_mul_mod_self_right]
      apply Nat.mod_eq_of_lt
      have hv_lt : v % r ≤ r - 1 := Nat.le_pred_of_lt (Nat.mod_lt v hr.pos)
      have hrb1 : 1 < r ^ b := Nat.one_lt_pow (by omega) hr.one_lt
      calc 1 + (v % r) * r ^ b ≤ 1 + (r - 1) * r ^ b := by gcongr
        _ < r ^ b + (r - 1) * r ^ b := by omega
        _ = r ^ (b + 1) := by
          have hr1 : 1 + (r - 1) = r := by omega
          calc r ^ b + (r - 1) * r ^ b = (1 + (r - 1)) * r ^ b := by ring
            _ = r * r ^ b := by rw [hr1]
            _ = r ^ (b + 1) := by rw [← pow_succ']
    have hv_pos : 1 ≤ v % r := by
      by_contra! h0
      exact hrv (Nat.dvd_of_mod_eq_zero (by omega))
    have hrb_pos : 1 ≤ r ^ b := Nat.one_le_pow b r hr.pos
    have hmul_le : r ^ b ≤ (v % r) * r ^ b := Nat.le_mul_of_pos_left _ hv_pos
    rw [hAmod, hBmod]
    omega
  · -- Case 2: b = a. Split on u % r = v % r.
    by_cases huv : u % r = v % r
    · -- Subcase 2b: u % r = v % r.
      have hAB_pos : 0 < A - B := by omega
      have hvu : v < u := by
        by_contra! hle
        have : A ≤ B := by rw [hA_eq, hB_eq]; gcongr
        omega
      have hAB_eq : A - B = (u - v) * r ^ b := by
        rw [hA_eq, hB_eq, Nat.add_sub_add_left]
        exact (Nat.sub_mul u v (r ^ b)).symm
      have hdvd_uv : r ∣ u - v := by
        have hmodZ : (u : ℤ) ≡ (v : ℤ) [ZMOD r] := Int.natCast_modEq_iff.mpr huv
        obtain ⟨k, hk⟩ := Int.ModEq.dvd hmodZ.symm
        have : ((u - v : ℕ) : ℤ) = (r : ℤ) * k := by rw [Nat.cast_sub hvu.le]; exact hk
        exact Int.natCast_dvd_natCast.mp ⟨k, this⟩
      have hdvd_AB : r ∣ A - B := by
        rw [hAB_eq]
        exact dvd_mul_of_dvd_left hdvd_uv _
      obtain ⟨c, w, hc1, hrw, hABw⟩ := factorization_split hr hAB_pos.ne' hdvd_AB
      have hcb : b + 1 ≤ c := by
        by_contra! hlt
        obtain ⟨t, ht⟩ := hdvd_uv
        have hpow_eq : w * r ^ c = t * r ^ (b + 1) := by
          rw [← hABw, hAB_eq, ht, pow_succ]
          ring
        have hcb_diff : b + 1 = c + (b + 1 - c) := by omega
        have hr_pos_c : 0 < r ^ c := pow_pos hr.pos c
        rw [hcb_diff, pow_add] at hpow_eq
        have hw_eq : w = t * r ^ (b + 1 - c) := by
          have : w * r ^ c = (t * r ^ (b + 1 - c)) * r ^ c := by
            calc w * r ^ c = t * (r ^ c * r ^ (b + 1 - c)) := hpow_eq
              _ = t * r ^ (b + 1 - c) * r ^ c := by ring
          exact Nat.eq_of_mul_eq_mul_right hr_pos_c this
        apply hrw
        rw [hw_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) t
      have hAw : A = B + w * r ^ c := by omega
      obtain ⟨m1, _, hm1_dvd⟩ := exists_mul_add_dvd hr v (A / r ^ c % r) hrv
      let m := 1 + m1 * r ^ (c - b)
      let n := m * (r - 1)
      have hm_pos : 0 < m := by omega
      refine hfinish n (c + 1) (Nat.mul_pos hm_pos hr_sub_pos) (by omega) ?_
      have hpn : p ^ n = A ^ m := by dsimp [n, A]; rw [mul_comm m (r - 1), pow_mul]
      have hqn : q ^ n = B ^ m := by dsimp [n, B]; rw [mul_comm m (r - 1), pow_mul]
      rw [hpn, hqn]
      have hBm_mod : B ^ m ≡ B + m1 * v * r ^ c [MOD r ^ (c + 1)] :=
        modEq_mul_lift hr hr3 hb1 (by omega) hB_eq
      have hAm_mod : A ^ m ≡ B ^ m + w * r ^ c [MOD r ^ (c + 1)] := by
        have hbin := modEq_add_pow_of_dvd B (w * r ^ c) hc1 (dvd_mul_left (r ^ c) w) m
        rw [← hAw] at hbin
        have hm1_mod : m * B ^ (m - 1) ≡ 1 [MOD r] := by
          have hm_r : m ≡ 1 [MOD r] := by
            dsimp [m]
            have hpow : r ∣ r ^ (c - b) := dvd_pow_self r (by omega)
            obtain ⟨t, ht⟩ := hpow
            rw [ht]
            have : 1 + m1 * (r * t) = 1 + (m1 * t) * r := by ring
            rw [this]
            exact modEq_add_mul _ _ _
          have hB_r : B ≡ 1 [MOD r] := by
            have hpow : r ∣ r ^ b := dvd_pow_self r (by omega)
            obtain ⟨t, ht⟩ := hpow
            rw [hB_eq, ht]
            have : 1 + v * (r * t) = 1 + (v * t) * r := by ring
            rw [this]
            exact modEq_add_mul _ _ _
          have hBp : B ^ (m - 1) ≡ 1 [MOD r] := by
            simpa using hB_r.pow (m - 1)
          simpa using hm_r.mul hBp
        have hterm : m * B ^ (m - 1) * (w * r ^ c) ≡ w * r ^ c [MOD r ^ (c + 1)] := by
          have hpos_mB : 1 ≤ m * B ^ (m - 1) := Nat.mul_pos hm_pos (pow_pos (by omega) _)
          have hdvd_1 : r ∣ m * B ^ (m - 1) - 1 := by
            have hZ : ((m * B ^ (m - 1) : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD r] :=
              Int.natCast_modEq_iff.mpr hm1_mod
            obtain ⟨k, hk⟩ := Int.ModEq.dvd hZ.symm
            have : ((m * B ^ (m - 1) - 1 : ℕ) : ℤ) = (r : ℤ) * k := by
              rw [Nat.cast_sub hpos_mB]; exact hk
            exact Int.natCast_dvd_natCast.mp ⟨k, this⟩
          obtain ⟨k, hk⟩ := hdvd_1
          have hmB_eq : m * B ^ (m - 1) = 1 + r * k := by omega
          rw [hmB_eq]
          have hmul_eq : (1 + r * k) * (w * r ^ c) = w * r ^ c + (k * w) * r ^ (c + 1) := by
            rw [pow_succ]; ring
          rw [hmul_eq]
          exact modEq_add_mul _ _ _
        exact hbin.trans (Nat.ModEq.add_left (B ^ m) hterm)
      have hAm_eq : A ^ m % r ^ (c + 1) = A % r ^ c := by
        have hAm_A : A ^ m ≡ A + m1 * v * r ^ c [MOD r ^ (c + 1)] := by
          have h1 := hAm_mod.trans (Nat.ModEq.add_right (w * r ^ c) hBm_mod)
          have h2 : B + m1 * v * r ^ c + w * r ^ c = A + m1 * v * r ^ c := by rw [hAw]; ring
          rwa [h2] at h1
        rw [Nat.ModEq] at hAm_A
        rw [hAm_A, add_mul_mod_eq_mod hr hm1_dvd]
      have hABm_c : B ^ m % r ^ c = A % r ^ c := by
        have hrc_dvd : r ^ c ∣ r ^ (c + 1) := Nat.pow_dvd_pow r (Nat.le_succ c)
        have h1 : A ^ m ≡ B ^ m + w * r ^ c [MOD r ^ c] := hAm_mod.of_dvd hrc_dvd
        have h2 : B ^ m + w * r ^ c ≡ B ^ m [MOD r ^ c] := modEq_add_mul _ _ _
        have h3 := (h1.trans h2).symm
        rw [Nat.ModEq] at h3
        have hAm_c : A ^ m % r ^ c = A % r ^ c := by
          have hlt := Nat.mod_lt A (pow_pos hr.pos c)
          calc A ^ m % r ^ c = (A ^ m % r ^ (c + 1)) % r ^ c := by
                  rw [Nat.mod_mod_of_dvd _ hrc_dvd]
            _ = (A % r ^ c) % r ^ c := by rw [hAm_eq]
            _ = A % r ^ c := Nat.mod_eq_of_lt hlt
        rw [h3, hAm_c]
      have hBm_decomp : B ^ m % r ^ (c + 1) = B ^ m % r ^ c + ((B ^ m / r ^ c) % r) * r ^ c := by
        have hdiv1 := Nat.div_add_mod (B ^ m) (r ^ c)
        have hdiv2 := Nat.div_add_mod (B ^ m / r ^ c) r
        have h1 : B ^ m = (B ^ m % r ^ c + (B ^ m / r ^ c % r) * r ^ c) +
            (B ^ m / r ^ c / r) * r ^ (c + 1) := by
          calc B ^ m = r ^ c * (B ^ m / r ^ c) + B ^ m % r ^ c := hdiv1.symm
            _ = r ^ c * (r * (B ^ m / r ^ c / r) + B ^ m / r ^ c % r) + B ^ m % r ^ c := by
                  rw [hdiv2]
            _ = (B ^ m % r ^ c + (B ^ m / r ^ c % r) * r ^ c) +
                  (B ^ m / r ^ c / r) * (r ^ c * r) := by ring
            _ = (B ^ m % r ^ c + (B ^ m / r ^ c % r) * r ^ c) +
                  (B ^ m / r ^ c / r) * r ^ (c + 1) := by rw [← pow_succ]
        conv_lhs => rw [h1, Nat.add_mul_mod_self_right]
        apply Nat.mod_eq_of_lt
        have hlt1 := Nat.mod_lt (B ^ m) (pow_pos hr.pos c)
        have hle2 : B ^ m / r ^ c % r ≤ r - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hr.pos)
        calc B ^ m % r ^ c + (B ^ m / r ^ c % r) * r ^ c
            < r ^ c + (r - 1) * r ^ c := by
              have : (B ^ m / r ^ c % r) * r ^ c ≤ (r - 1) * r ^ c := by gcongr
              omega
          _ = r ^ (c + 1) := by
              have hr1 : 1 + (r - 1) = r := by omega
              calc r ^ c + (r - 1) * r ^ c = (1 + (r - 1)) * r ^ c := by ring
                _ = r * r ^ c := by rw [hr1]
                _ = r ^ (c + 1) := by rw [← pow_succ']
      have hdigit_ne : B ^ m / r ^ c % r ≠ 0 := by
        intro h0
        have hAB_mod : A ^ m ≡ B ^ m [MOD r ^ (c + 1)] := by
          rw [Nat.ModEq, hAm_eq, hBm_decomp, h0, zero_mul, add_zero, hABm_c]
        have hw_mod : B ^ m ≡ B ^ m + w * r ^ c [MOD r ^ (c + 1)] := hAB_mod.symm.trans hAm_mod
        rw [← Int.natCast_modEq_iff] at hw_mod
        have hdvd_w : (r ^ (c + 1) : ℤ) ∣ (w : ℤ) * (r ^ c : ℤ) := by
          have h := Int.ModEq.dvd hw_mod
          push_cast at h
          have hsub : (B ^ m : ℤ) + (w : ℤ) * (r ^ c : ℤ) - (B ^ m : ℤ) = (w : ℤ) * (r ^ c : ℤ) := by
            ring
          rwa [hsub] at h
        have hdvd_wN : r ^ (c + 1) ∣ w * r ^ c := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_w)
        rw [pow_succ'] at hdvd_wN
        have hrc_pos : 0 < r ^ c := pow_pos hr.pos c
        exact hrw ((Nat.mul_dvd_mul_iff_right hrc_pos).mp hdvd_wN)
      have hdigit_pos : 1 ≤ B ^ m / r ^ c % r := Nat.one_le_iff_ne_zero.mpr hdigit_ne
      have hmul_le : r ^ c ≤ (B ^ m / r ^ c % r) * r ^ c := Nat.le_mul_of_pos_left _ hdigit_pos
      rw [hAm_eq, hBm_decomp, hABm_c]
      calc A % r ^ c < A % r ^ c + r ^ c := Nat.lt_add_of_pos_right (pow_pos hr.pos c)
        _ ≤ A % r ^ c + B ^ m / r ^ c % r * r ^ c := Nat.add_le_add_left hmul_le _
    · -- Subcase 2a: u % r ≠ v % r.
      obtain ⟨m, hm_pos, hm_lt, hm_mod⟩ := exists_pos_mul_mod hr u hru
      let n := m * (r - 1)
      refine hfinish n (b + 1) (Nat.mul_pos hm_pos hr_sub_pos) (by omega) ?_
      have hpn : p ^ n = A ^ m := by dsimp [n, A]; rw [mul_comm m (r - 1), pow_mul]
      have hqn : q ^ n = B ^ m := by dsimp [n, B]; rw [mul_comm m (r - 1), pow_mul]
      rw [hpn, hqn]
      have hAm_pow : A ^ m ≡ 1 + m * u * r ^ b [MOD r ^ (b + 1)] :=
        modEq_one_add_mul_pow hb1 (by rw [hA_eq]) m
      have hBm_pow : B ^ m ≡ 1 + m * v * r ^ b [MOD r ^ (b + 1)] :=
        modEq_one_add_mul_pow hb1 (by rw [hB_eq]) m
      have hAm_eq : A ^ m % r ^ (b + 1) = 1 + r ^ b := by
        have hdecomp : 1 + m * u * r ^ b = (1 + r ^ b) + (m * u / r) * r ^ (b + 1) := by
          have hdiv := Nat.div_add_mod (m * u) r
          calc 1 + m * u * r ^ b = 1 + (r * (m * u / r) + m * u % r) * r ^ b := by rw [hdiv]
            _ = (1 + 1 * r ^ b) + (m * u / r) * (r * r ^ b) := by rw [hm_mod]; ring
            _ = (1 + r ^ b) + (m * u / r) * r ^ (b + 1) := by rw [← pow_succ', one_mul]
        have hmod1 : A ^ m ≡ 1 + r ^ b [MOD r ^ (b + 1)] := by
          rw [hdecomp] at hAm_pow
          exact hAm_pow.trans (modEq_add_mul _ _ _)
        rw [Nat.ModEq] at hmod1
        rw [hmod1]
        apply Nat.mod_eq_of_lt
        have hrb1 : 1 < r ^ b := Nat.one_lt_pow (by omega) hr.one_lt
        have h2rb : 1 + r ^ b < 2 * r ^ b := by omega
        have h2r : 2 * r ^ b < r * r ^ b := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hr.pos b)
        rw [pow_succ']
        omega
      have hmv_ne0 : m * v % r ≠ 0 := by
        intro h0
        have hd : r ∣ m * v := Nat.dvd_of_mod_eq_zero h0
        rcases hr.dvd_mul.mp hd with hrm | hrv'
        · exact absurd (Nat.le_of_dvd hm_pos hrm) (not_le_of_gt hm_lt)
        · exact hrv hrv'
      have hmv_ne1 : m * v % r ≠ 1 := by
        intro h1
        have : Fact r.Prime := ⟨hr⟩
        have hmZ : (m : ZMod r) ≠ 0 := by
          intro h0
          have hd := (ZMod.natCast_eq_zero_iff m r).mp h0
          exact absurd (Nat.le_of_dvd hm_pos hd) (not_le_of_gt hm_lt)
        have hm1 : (m : ZMod r) * (u : ZMod r) = 1 := by
          have := (ZMod.natCast_eq_natCast_iff (m * u) 1 r).mpr (by
            rw [Nat.ModEq, hm_mod, Nat.mod_eq_of_lt hr.one_lt])
          simpa using this
        have hm2 : (m : ZMod r) * (v : ZMod r) = 1 := by
          have := (ZMod.natCast_eq_natCast_iff (m * v) 1 r).mpr (by
            rw [Nat.ModEq, h1, Nat.mod_eq_of_lt hr.one_lt])
          simpa using this
        have huvZ : (u : ZMod r) = (v : ZMod r) := mul_left_cancel₀ hmZ (hm1.trans hm2.symm)
        exact huv ((ZMod.natCast_eq_natCast_iff u v r).mp huvZ)
      have hBm_eq : B ^ m % r ^ (b + 1) = 1 + (m * v % r) * r ^ b := by
        have hdecomp : 1 + m * v * r ^ b =
            (1 + (m * v % r) * r ^ b) + (m * v / r) * r ^ (b + 1) := by
          have hdiv := Nat.div_add_mod (m * v) r
          calc 1 + m * v * r ^ b = 1 + (r * (m * v / r) + m * v % r) * r ^ b := by rw [hdiv]
            _ = (1 + (m * v % r) * r ^ b) + (m * v / r) * (r * r ^ b) := by ring
            _ = (1 + (m * v % r) * r ^ b) + (m * v / r) * r ^ (b + 1) := by rw [← pow_succ']
        have hmod1 : B ^ m ≡ 1 + (m * v % r) * r ^ b [MOD r ^ (b + 1)] := by
          rw [hdecomp] at hBm_pow
          exact hBm_pow.trans (modEq_add_mul _ _ _)
        rw [Nat.ModEq] at hmod1
        rw [hmod1]
        apply Nat.mod_eq_of_lt
        have hmv_le : m * v % r ≤ r - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hr.pos)
        have hrb1 : 1 < r ^ b := Nat.one_lt_pow (by omega) hr.one_lt
        calc 1 + (m * v % r) * r ^ b ≤ 1 + (r - 1) * r ^ b := by gcongr
          _ < r ^ b + (r - 1) * r ^ b := by omega
          _ = r ^ (b + 1) := by
            have hr1 : 1 + (r - 1) = r := by omega
            calc r ^ b + (r - 1) * r ^ b = (1 + (r - 1)) * r ^ b := by ring
              _ = r * r ^ b := by rw [hr1]
              _ = r ^ (b + 1) := by rw [← pow_succ']
      have h2_le : 2 ≤ m * v % r := by omega
      have hmul_le : 2 * r ^ b ≤ (m * v % r) * r ^ b := Nat.mul_le_mul_right _ h2_le
      have hrb_pos : 1 ≤ r ^ b := Nat.one_le_pow b r hr.pos
      rw [hAm_eq, hBm_eq]
      omega
  · -- Case 3: a < b.
    obtain ⟨m1, _, hm1_dvd⟩ := exists_mul_add_dvd hr u (A / r ^ b % r) hru
    let m := 1 + m1 * r ^ (b - a)
    let n := m * (r - 1)
    have hm_pos : 0 < m := by omega
    refine hfinish n (b + 1) (Nat.mul_pos hm_pos hr_sub_pos) (by omega) ?_
    have hpn : p ^ n = A ^ m := by dsimp [n, A]; rw [mul_comm m (r - 1), pow_mul]
    have hqn : q ^ n = B ^ m := by dsimp [n, B]; rw [mul_comm m (r - 1), pow_mul]
    rw [hpn, hqn]
    have hAm_eq : A ^ m % r ^ (b + 1) = A % r ^ b := by
      have hAm_pow := modEq_mul_lift hr hr3 ha1 hab hA_eq (m1 := m1)
      rw [Nat.ModEq] at hAm_pow
      rw [hAm_pow, add_mul_mod_eq_mod hr hm1_dvd]
    have hBm_eq : B ^ m % r ^ (b + 1) = 1 + (v % r) * r ^ b := by
      have hBm_pow : B ^ m ≡ 1 + m * v * r ^ b [MOD r ^ (b + 1)] :=
        modEq_one_add_mul_pow hb1 (by rw [hB_eq]) m
      have hm_r : r ∣ m - 1 := by
        have hm1_sub : m - 1 = m1 * r ^ (b - a) := by dsimp [m]; omega
        rw [hm1_sub]
        exact dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) m1
      obtain ⟨t, ht⟩ := hm_r
      have hm_eq : m = 1 + r * t := by omega
      have hdecomp : 1 + m * v * r ^ b =
          (1 + (v % r) * r ^ b) + (t * v + v / r) * r ^ (b + 1) := by
        have hdiv : r * (v / r) + v % r = v := Nat.div_add_mod v r
        calc 1 + m * v * r ^ b
            = 1 + (1 + r * t) * v * r ^ b := by rw [hm_eq]
          _ = 1 + v * r ^ b + t * v * (r * r ^ b) := by ring
          _ = 1 + (r * (v / r) + v % r) * r ^ b + t * v * (r * r ^ b) := by
                nth_rw 1 [← hdiv]
          _ = (1 + (v % r) * r ^ b) + (t * v + v / r) * (r * r ^ b) := by ring
          _ = (1 + (v % r) * r ^ b) + (t * v + v / r) * r ^ (b + 1) := by rw [← pow_succ']
      have hmod1 : B ^ m ≡ 1 + (v % r) * r ^ b [MOD r ^ (b + 1)] := by
        rw [hdecomp] at hBm_pow
        exact hBm_pow.trans (modEq_add_mul _ _ _)
      rw [Nat.ModEq] at hmod1
      rw [hmod1]
      apply Nat.mod_eq_of_lt
      have hv_lt : v % r ≤ r - 1 := Nat.le_pred_of_lt (Nat.mod_lt v hr.pos)
      have hrb1 : 1 < r ^ b := Nat.one_lt_pow (by omega) hr.one_lt
      calc 1 + (v % r) * r ^ b ≤ 1 + (r - 1) * r ^ b := by gcongr
        _ < r ^ b + (r - 1) * r ^ b := by omega
        _ = r ^ (b + 1) := by
          have hr1 : 1 + (r - 1) = r := by omega
          calc r ^ b + (r - 1) * r ^ b = (1 + (r - 1)) * r ^ b := by ring
            _ = r * r ^ b := by rw [hr1]
            _ = r ^ (b + 1) := by rw [← pow_succ']
    have hv_pos : 1 ≤ v % r := by
      by_contra! h0
      exact hrv (Nat.dvd_of_mod_eq_zero (by omega))
    have hmul_le : r ^ b ≤ (v % r) * r ^ b := Nat.le_mul_of_pos_left _ hv_pos
    have hlt_b := Nat.mod_lt A (pow_pos hr.pos b)
    rw [hAm_eq, hBm_eq]
    omega
