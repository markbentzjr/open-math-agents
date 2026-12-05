import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2

-- Proof of CollatzConjecture.collatz_conjecture.R3.H1.R2.H1 (Terras's 1976 theorem)
-- Credit: @Twalways

/-!
# Terras's 1976 Stopping-Time Density Theorem

We prove unconditionally that the set of integers `n >= 2` that never drop strictly below `n`
under the ordinary Collatz map has natural density `0`:

1. **Compressed Collatz map `T`** (`n / 2` if even, `(3 * n + 1) / 2` if odd): every iterate
   `T^[k] n` is an iterate `collatzStep^[s] n` of the ordinary Collatz map.
2. **Exact affine formula & modular invariance**: for every `k, n, q : ℕ`,
   `pcode k (n + 2 ^ k * q) = pcode k n` and `T^[k] (n + 2 ^ k * q) = T^[k] n + 3 ^ (ocount k n) * q`.
3. **Terras's bijection theorem**: the `k`-bit parity encoding `pcode k` is injective (hence
   bijective) on `Finset.range (2 ^ k)`.
4. **Exact integer variance & Chebyshev concentration**: summing `(2 * popcount k w - k)^2` over
   `w ∈ Finset.range (2 ^ k)` equals `k * 2 ^ k`, forcing the number of non-contracting residue
   classes modulo `2 ^ k` (where `3 * k < 5 * ocount k r`) to be at most `25 * 2 ^ k / k`.
5. **Density zero**: choosing `k = 100 * d` gives `d * card < X` for all sufficiently large `X`.
-/

open CollatzConjecture

/-- Compressed (Terras) Collatz map: `n / 2` for even `n`, `(3 * n + 1) / 2` for odd `n`. -/
private def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_is_collatz_iter (n : ℕ) : ∃ s : ℕ, collatzStep^[s] n = T n := by
  unfold T
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    have he : Even n := Nat.even_iff.mpr h
    simp [collatzStep, he, h]
  · refine ⟨2, ?_⟩
    have ho : ¬ Even n := by rw [Nat.even_iff]; exact h
    have hs1 : collatzStep n = 3 * n + 1 := by simp [collatzStep, ho]
    have he1 : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hs2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by simp [collatzStep, he1]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, if_neg h]

private lemma T_iter_is_collatz_iter (k : ℕ) : ∀ n : ℕ, ∃ s : ℕ, collatzStep^[s] n = T^[k] n := by
  induction k with
  | zero => intro n; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n
    obtain ⟨s1, hs1⟩ := T_is_collatz_iter n
    obtain ⟨s2, hs2⟩ := ih (T n)
    refine ⟨s2 + s1, ?_⟩
    rw [Function.iterate_add_apply, hs1, hs2, Function.iterate_succ_apply]

private lemma T_le_two_mul_add_one (n : ℕ) : T n ≤ 2 * n + 1 := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_add_one_le (k : ℕ) : ∀ n : ℕ, T^[k] n + 1 ≤ 2 ^ k * (n + 1) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    have h1 := ih (T n)
    have h2 : T n + 1 ≤ 2 * (n + 1) := by
      have := T_le_two_mul_add_one n
      omega
    calc T^[k] (T n) + 1
        ≤ 2 ^ k * (T n + 1) := h1
      _ ≤ 2 ^ k * (2 * (n + 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (k + 1) * (n + 1) := by rw [pow_succ']; ring

/-- `k`-bit parity vector of the first `k` Terras steps, packed as a natural number `< 2 ^ k`. -/
private def pcode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + 2 * pcode k (T n)

/-- Number of odd steps during the first `k` Terras steps. -/
private def ocount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ocount k (T n)

/-- Popcount of the lowest `k` bits of `w`. -/
private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => w % 2 + popcount k (w / 2)

private lemma pcode_lt : ∀ k n : ℕ, pcode k n < 2 ^ k
  | 0, _ => by simp [pcode]
  | k + 1, n => by
    simp only [pcode]
    have ih := pcode_lt k (T n)
    rw [pow_succ']
    omega

private lemma popcount_pcode : ∀ k n : ℕ, popcount k (pcode k n) = ocount k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [pcode, popcount, ocount]
    have hmod : (n % 2 + 2 * pcode k (T n)) % 2 = n % 2 := by omega
    have hdiv : (n % 2 + 2 * pcode k (T n)) / 2 = pcode k (T n) := by omega
    rw [hmod, hdiv, popcount_pcode k (T n)]

private lemma T_add_two_pow_mul (k n q : ℕ) :
    pcode k (n + 2 ^ k * q) = pcode k n ∧
    ocount k (n + 2 ^ k * q) = ocount k n ∧
    T^[k] (n + 2 ^ k * q) = T^[k] n + 3 ^ ocount k n * q := by
  induction k generalizing n q with
  | zero => simp [pcode, ocount]
  | succ k ih =>
    have hmod : (n + 2 ^ (k + 1) * q) % 2 = n % 2 := by
      rw [pow_succ', mul_assoc]
      omega
    by_cases he : n % 2 = 0
    · have he' : (n + 2 ^ (k + 1) * q) % 2 = 0 := by omega
      have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * q := by
        simp only [T, if_pos he', if_pos he]
        rw [pow_succ', mul_assoc]
        omega
      obtain ⟨hp, ho, hTk⟩ := ih (T n) q
      refine ⟨?_, ?_, ?_⟩
      · simp only [pcode, hmod, hT, hp]
      · simp only [ocount, hmod, hT, ho]
      · simp only [Function.iterate_succ_apply, ocount, he, zero_add]
        rw [hT, hTk]
    · have ho1 : n % 2 = 1 := by omega
      have ho1' : (n + 2 ^ (k + 1) * q) % 2 = 1 := by omega
      have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * (3 * q) := by
        simp only [T, if_neg (show (n + 2 ^ (k + 1) * q) % 2 ≠ 0 by omega), if_neg he]
        have hrew : 3 * (n + 2 ^ (k + 1) * q) + 1 = (3 * n + 1) + 2 * (2 ^ k * (3 * q)) := by
          rw [pow_succ']; ring
        rw [hrew]
        omega
      obtain ⟨hp, ho, hTk⟩ := ih (T n) (3 * q)
      refine ⟨?_, ?_, ?_⟩
      · simp only [pcode, hmod, hT, hp]
      · simp only [ocount, hmod, hT, ho]
      · simp only [Function.iterate_succ_apply, ocount, ho1]
        rw [hT, hTk, pow_add, pow_one]
        ring

private lemma pcode_mod (k n : ℕ) : pcode k (n % 2 ^ k) = pcode k n := by
  have h := (T_add_two_pow_mul k (n % 2 ^ k) (n / 2 ^ k)).1
  have hdiv : n % 2 ^ k + 2 ^ k * (n / 2 ^ k) = n := by
    have := Nat.div_add_mod n (2 ^ k)
    omega
  rw [hdiv] at h
  exact h.symm

private lemma dvd_sub_of_mod_eq {m x y : ℕ} (hxy : y ≤ x) (hmod : x % m = y % m) :
    m ∣ x - y := by
  have hx : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  have hy : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
  have hq : y / m ≤ x / m := Nat.div_le_div_right hxy
  refine ⟨x / m - y / m, ?_⟩
  rw [Nat.mul_sub]
  omega

private lemma pcode_inj : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → pcode k a = pcode k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, heq => by
    simp only [pcode] at heq
    have hpar : a % 2 = b % 2 := by omega
    have htail : pcode k (T a) = pcode k (T b) := by omega
    have htail_mod : pcode k (T a % 2 ^ k) = pcode k (T b % 2 ^ k) := by
      rw [pcode_mod, pcode_mod, htail]
    have hTmod : T a % 2 ^ k = T b % 2 ^ k :=
      pcode_inj k (T a % 2 ^ k) (T b % 2 ^ k)
        (Nat.mod_lt _ (pow_pos (by omega) k))
        (Nat.mod_lt _ (pow_pos (by omega) k)) htail_mod
    by_cases h0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      have hTa : T a = a / 2 := by simp [T, h0]
      have hTb : T b = b / 2 := by simp [T, hb0]
      rw [hTa, hTb] at hTmod
      have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hTmod
      omega
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hTa : T a = (3 * a + 1) / 2 := by simp [T, h0]
      have hTb : T b = (3 * b + 1) / 2 := by simp [T, show b % 2 ≠ 0 by omega]
      rw [hTa, hTb] at hTmod
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (k + 1)
      by_cases hab : b ≤ a
      · have hdvd1 : 2 ^ k ∣ (3 * a + 1) / 2 - (3 * b + 1) / 2 :=
          dvd_sub_of_mod_eq (by omega) hTmod
        have hdvd2 : 2 ^ (k + 1) ∣ 3 * (a - b) := by
          obtain ⟨t, ht⟩ := hdvd1
          refine ⟨t, ?_⟩
          have h2 : 3 * (a - b) = 2 * ((3 * a + 1) / 2 - (3 * b + 1) / 2) := by omega
          rw [h2, ht, pow_succ', mul_assoc]
        have hdvd3 : 2 ^ (k + 1) ∣ (a - b) := hcop.dvd_of_dvd_mul_left hdvd2
        have hsub0 : a - b = 0 := by
          by_contra hne
          have hle := Nat.le_of_dvd (by omega) hdvd3
          omega
        omega
      · have hba : a ≤ b := by omega
        have hdvd1 : 2 ^ k ∣ (3 * b + 1) / 2 - (3 * a + 1) / 2 :=
          dvd_sub_of_mod_eq (by omega) hTmod.symm
        have hdvd2 : 2 ^ (k + 1) ∣ 3 * (b - a) := by
          obtain ⟨t, ht⟩ := hdvd1
          refine ⟨t, ?_⟩
          have h2 : 3 * (b - a) = 2 * ((3 * b + 1) / 2 - (3 * a + 1) / 2) := by omega
          rw [h2, ht, pow_succ', mul_assoc]
        have hdvd3 : 2 ^ (k + 1) ∣ (b - a) := hcop.dvd_of_dvd_mul_left hdvd2
        have hsub0 : b - a = 0 := by
          by_contra hne
          have hle := Nat.le_of_dvd (by omega) hdvd3
          omega
        omega

private lemma card_ocount_eq_popcount (k : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun r => 3 * k < 5 * ocount k r)).card =
    ((Finset.range (2 ^ k)).filter (fun w => 3 * k < 5 * popcount k w)).card := by
  have himg_eq : (Finset.range (2 ^ k)).image (pcode k) = Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_range.mpr (pcode_lt k r)
    · rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      exact pcode_inj k a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  apply Finset.card_bij (fun r _ => pcode k r)
  · intro r hr
    obtain ⟨hrlt, hoc⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pcode_lt k r), ?_⟩
    rw [popcount_pcode]
    exact hoc
  · intro a ha b hb hab
    exact pcode_inj k a b
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab
  · intro w hw
    obtain ⟨hwlt, hpop⟩ := Finset.mem_filter.mp hw
    have hwmem : w ∈ (Finset.range (2 ^ k)).image (pcode k) := by rw [himg_eq]; exact hwlt
    obtain ⟨r, hr, hpr⟩ := Finset.mem_image.mp hwmem
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, hpr⟩
    rw [← popcount_pcode, hpr]
    exact hpop

private lemma sum_range_two_mul (f : ℕ → ℤ) (m : ℕ) :
    ∑ w ∈ Finset.range (2 * m), f w = ∑ w ∈ Finset.range m, (f (2 * w) + f (2 * w + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma popcount_variance : ∀ k : ℕ,
    ∑ w ∈ Finset.range (2 ^ k), ((2 * (popcount k w : ℤ) - k) ^ 2) = (k : ℤ) * (2 ^ k : ℤ)
  | 0 => by simp [popcount]
  | k + 1 => by
    rw [pow_succ', sum_range_two_mul]
    have hstep : ∀ w : ℕ,
        ((2 * (popcount (k + 1) (2 * w) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
         (2 * (popcount (k + 1) (2 * w + 1) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2) =
        2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) + 2 := by
      intro w
      have h0 : popcount (k + 1) (2 * w) = popcount k w := by
        simp only [popcount]
        have hm : (2 * w) % 2 = 0 := by omega
        have hd : (2 * w) / 2 = w := by omega
        rw [hm, hd, zero_add]
      have h1 : popcount (k + 1) (2 * w + 1) = 1 + popcount k w := by
        simp only [popcount]
        have hm : (2 * w + 1) % 2 = 1 := by omega
        have hd : (2 * w + 1) / 2 = w := by omega
        rw [hm, hd]
      rw [h0, h1]
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [popcount_variance k]
    push_cast
    ring

private lemma bad_residues_bound (k : ℕ) (hk : 0 < k) :
    k * ((Finset.range (2 ^ k)).filter (fun r => 3 * k < 5 * ocount k r)).card ≤ 25 * 2 ^ k := by
  rw [card_ocount_eq_popcount k]
  let S := (Finset.range (2 ^ k)).filter (fun w => 3 * k < 5 * popcount k w)
  have hterm : ∀ w ∈ S, ((k : ℤ) ^ 2) ≤ 25 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
    intro w hw
    have hgt : 3 * k < 5 * popcount k w := (Finset.mem_filter.mp hw).2
    have hlin : (k : ℤ) ≤ 5 * (2 * (popcount k w : ℤ) - (k : ℤ)) := by omega
    have hsq : (k : ℤ) ^ 2 ≤ (5 * (2 * (popcount k w : ℤ) - (k : ℤ))) ^ 2 := by nlinarith
    linarith
  have hsum_le :
      (S.card : ℤ) * (k : ℤ) ^ 2 ≤
        ∑ w ∈ Finset.range (2 ^ k), 25 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
    calc (S.card : ℤ) * (k : ℤ) ^ 2
        = ∑ _w ∈ S, ((k : ℤ) ^ 2) := by simp [Finset.sum_const]
      _ ≤ ∑ w ∈ S, 25 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ w ∈ Finset.range (2 ^ k), 25 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro w _ _
          positivity
  rw [← Finset.mul_sum, popcount_variance k] at hsum_le
  have hnat : S.card * k ^ 2 ≤ 25 * k * 2 ^ k := by
    have : ((S.card * k ^ 2 : ℕ) : ℤ) ≤ ((25 * k * 2 ^ k : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.mp this
  have hmul : k * (k * S.card) ≤ k * (25 * 2 ^ k) := by
    calc k * (k * S.card) = S.card * k ^ 2 := by ring
      _ ≤ 25 * k * 2 ^ k := hnat
      _ = k * (25 * 2 ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk

private lemma pow_three_lt_two_of_ratio {k j : ℕ} (hk : 0 < k) (h : 5 * j ≤ 3 * k) :
    3 ^ j < 2 ^ k := by
  have h1 : (3 ^ j) ^ 5 ≤ 27 ^ k := by
    calc (3 ^ j) ^ 5 = 3 ^ (5 * j) := by rw [← pow_mul, mul_comm]
      _ ≤ 3 ^ (3 * k) := Nat.pow_le_pow_right (by omega) h
      _ = (3 ^ 3) ^ k := pow_mul 3 3 k
      _ = 27 ^ k := by norm_num
  have h2 : 27 ^ k < 32 ^ k := Nat.pow_lt_pow_left (by omega) (Nat.ne_of_gt hk)
  have h3 : 32 ^ k = (2 ^ k) ^ 5 := by
    calc 32 ^ k = (2 ^ 5) ^ k := by norm_num
      _ = 2 ^ (5 * k) := (pow_mul 2 5 k).symm
      _ = 2 ^ (k * 5) := by rw [mul_comm]
      _ = (2 ^ k) ^ 5 := pow_mul 2 k 5
  have hpow : (3 ^ j) ^ 5 < (2 ^ k) ^ 5 := by omega
  by_contra hge
  have hle : (2 ^ k) ^ 5 ≤ (3 ^ j) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  omega

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2.H1 := by
  classical
  intro d hd
  set k := 100 * d
  have hk : 0 < k := by omega
  let BadRes := (Finset.range (2 ^ k)).filter (fun r => 3 * k < 5 * ocount k r)
  have hbad_res : 4 * d * BadRes.card ≤ 2 ^ k := by
    have hb := bad_residues_bound k hk
    have hmul : 25 * (4 * d * BadRes.card) ≤ 25 * 2 ^ k := by
      calc 25 * (4 * d * BadRes.card) = k * BadRes.card := by dsimp [k]; ring
        _ ≤ 25 * 2 ^ k := hb
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 25)
  set C := 2 ^ k * 4 ^ k + 2 ^ k
  set N := 4 * d * (C + 2 ^ k) + 1
  refine ⟨N, ?_⟩
  intro X hX
  let NeverDrop := (Finset.range X).filter (fun n => 2 ≤ n ∧ ∀ i : ℕ, n ≤ collatzStep^[i] n)
  let LargeBad := (Finset.range (X / 2 ^ k + 1)).biUnion
    (fun q => BadRes.image (fun r => r + 2 ^ k * q))
  have hcov : NeverDrop ⊆ Finset.range C ∪ LargeBad := by
    intro n hn
    obtain ⟨hnX, _, hnd⟩ := Finset.mem_filter.mp hn
    have hn_lt : n < X := Finset.mem_range.mp hnX
    by_cases hltC : n < C
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hltC)
    · apply Finset.mem_union_right
      set r := n % 2 ^ k
      set q := n / 2 ^ k
      have hr_lt : r < 2 ^ k := Nat.mod_lt n (pow_pos (by omega) k)
      have hdiv : r + 2 ^ k * q = n := by
        have := Nat.div_add_mod n (2 ^ k)
        dsimp [r, q]
        omega
      have hq_ge : 4 ^ k ≤ q := by
        have h1 : 2 ^ k * 4 ^ k + 2 ^ k ≤ r + 2 ^ k * q := by
          rw [hdiv]
          dsimp [C] at hltC
          omega
        have h2 : 2 ^ k * 4 ^ k ≤ 2 ^ k * q := by omega
        exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) k)
      have hbad_r : 3 * k < 5 * ocount k r := by
        by_contra hgood
        have hle : 5 * ocount k r ≤ 3 * k := by omega
        have h3lt : 3 ^ ocount k r < 2 ^ k := pow_three_lt_two_of_ratio hk hle
        have hTr : T^[k] r < 4 ^ k := by
          have h1 := T_iter_add_one_le k r
          have h2 : 2 ^ k * (r + 1) ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ (by omega)
          have h3 : 2 ^ k * 2 ^ k = 4 ^ k := by
            rw [← mul_pow]
            norm_num
          omega
        have hTn : T^[k] n < n := by
          have haff := (T_add_two_pow_mul k r q).2.2
          rw [hdiv] at haff
          have hmul : 3 ^ ocount k r * q + q ≤ 2 ^ k * q := by
            have : 3 ^ ocount k r + 1 ≤ 2 ^ k := by omega
            calc 3 ^ ocount k r * q + q = (3 ^ ocount k r + 1) * q := by ring
              _ ≤ 2 ^ k * q := Nat.mul_le_mul_right q this
          omega
        obtain ⟨s, hs⟩ := T_iter_is_collatz_iter k n
        have hge := hnd s
        omega
      have hq_lt : q < X / 2 ^ k + 1 := by
        have : q ≤ X / 2 ^ k := Nat.div_le_div_right (le_of_lt hn_lt)
        omega
      refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hbad_r⟩, hdiv⟩
  have hcard_le : NeverDrop.card ≤ C + (X / 2 ^ k + 1) * BadRes.card := by
    calc NeverDrop.card
        ≤ (Finset.range C ∪ LargeBad).card := Finset.card_le_card hcov
      _ ≤ (Finset.range C).card + LargeBad.card := Finset.card_union_le _ _
      _ ≤ C + ∑ _q ∈ Finset.range (X / 2 ^ k + 1), (BadRes.image (fun r => r + 2 ^ k * _q)).card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le C
      _ ≤ C + ∑ _q ∈ Finset.range (X / 2 ^ k + 1), BadRes.card :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)) C
      _ = C + (X / 2 ^ k + 1) * BadRes.card := by
          simp [Finset.sum_const, smul_eq_mul]
  have hBadRes_le : BadRes.card ≤ 2 ^ k := by
    calc BadRes.card ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range _
  have h4d_div : 4 * d * ((X / 2 ^ k) * BadRes.card) ≤ X := by
    calc 4 * d * ((X / 2 ^ k) * BadRes.card)
        = (X / 2 ^ k) * (4 * d * BadRes.card) := by ring
      _ ≤ (X / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_left _ hbad_res
      _ = 2 ^ k * (X / 2 ^ k) := mul_comm _ _
      _ ≤ X := Nat.mul_div_le X (2 ^ k)
  have h4d_rem : 4 * d * (C + BadRes.card) < X := by
    have h1 : 4 * d * (C + BadRes.card) ≤ 4 * d * (C + 2 ^ k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hBadRes_le C)
    omega
  have h4d_all : 4 * (d * NeverDrop.card) < 4 * X := by
    have hmul := Nat.mul_le_mul_left (4 * d) hcard_le
    have hexp : 4 * d * (C + (X / 2 ^ k + 1) * BadRes.card) =
        4 * d * (C + BadRes.card) + 4 * d * ((X / 2 ^ k) * BadRes.card) := by ring
    have hassoc : 4 * (d * NeverDrop.card) = 4 * d * NeverDrop.card := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left h4d_all
