import OMAStatements.S_oeis_a362866
import Mathlib

namespace OMA.S_oeis_a362866.Proof

private lemma tri_le_iff_le_rowLen (n k : ℕ) :
    k * (k + 1) / 2 ≤ n ↔ k ≤ rowLen n := by
  unfold rowLen
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
    have hev : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (k + 1), by rw [hm]; ring⟩
      · exact ⟨k * (m + 1), by rw [hm]; ring⟩
    exact Nat.mul_div_cancel' hev
  have hsq : (2 * k + 1) ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
    zify; nlinarith
  have hs_pos : 1 ≤ Nat.sqrt (8 * n + 1) := by
    exact Nat.le_sqrt.mpr (by omega)
  constructor
  · intro hle
    have h1 : 2 * k + 1 ≤ Nat.sqrt (8 * n + 1) := by
      apply Nat.le_sqrt.mpr
      nlinarith
    omega
  · intro hle
    have h1 : 2 * k + 1 ≤ Nat.sqrt (8 * n + 1) := by omega
    have h2' : (2 * k + 1) * (2 * k + 1) ≤ 8 * n + 1 := Nat.le_sqrt.mp h1
    nlinarith

private lemma four_le_rowLen_iff (n : ℕ) : 4 ≤ rowLen n ↔ 10 ≤ n := by
  rw [← tri_le_iff_le_rowLen]

private lemma width_succ (n k : ℕ) :
    width249223 n (k + 1) =
      width249223 n k + (if (k + 1) % 2 = 1 then (1 : ℤ) else -1) * (T237048 n (k + 1) : ℤ) := by
  unfold width249223
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
  rw [hIcc, Finset.sum_insert hnot, add_comm]

private lemma width_zero (n : ℕ) : width249223 n 0 = 0 := by
  simp [width249223]

private lemma T237048_val_le_one (n k : ℕ) : T237048 n k = 0 ∨ T237048 n k = 1 := by
  unfold T237048; split_ifs <;> simp

private lemma T237048_one {n : ℕ} (hn : 1 ≤ n) : T237048 n 1 = 1 := by
  unfold T237048; rw [if_pos]; refine ⟨le_rfl, by omega, by simp⟩

private lemma width_one_eq {n : ℕ} (hn : 1 ≤ n) : width249223 n 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, width_succ, width_zero, T237048_one hn]
  norm_num

private lemma T237048_odd_iff {n k : ℕ} (hk : 1 ≤ k) (hodd : k % 2 = 1) (htri : k * (k + 1) / 2 ≤ n) :
    T237048 n k = 1 ↔ k ∣ n := by
  unfold T237048
  have hsub : k ∣ (k * (k - 1) / 2) := by
    refine ⟨(k - 1) / 2, ?_⟩
    have h2 : 2 * ((k - 1) / 2) = k - 1 := by omega
    have hmul : 2 * (k * ((k - 1) / 2)) = k * (k - 1) := by nlinarith
    have hdiv : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      have : 2 ∣ k * (k - 1) := ⟨k * ((k - 1) / 2), by linarith⟩
      exact Nat.mul_div_cancel' this
    omega
  have hle : k * (k - 1) / 2 ≤ n := by
    have : k * (k - 1) ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
    omega
  have hdvd_iff : k ∣ (n - k * (k - 1) / 2) ↔ k ∣ n := by
    constructor
    · intro h
      have := dvd_add h hsub
      rwa [Nat.sub_add_cancel hle] at this
    · intro h
      exact Nat.dvd_sub h hsub
  simp only [hk, htri, true_and, hdvd_iff]
  split_ifs with h <;> simp [h]

private lemma T237048_even_iff {n m : ℕ} (hm : 1 ≤ m) (htri : (2 * m) * (2 * m + 1) / 2 ≤ n) :
    T237048 n (2 * m) = 1 ↔ n % (2 * m) = m := by
  unfold T237048
  have htri_val : (2 * m) * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hle : (2 * m) * (2 * m - 1) / 2 ≤ n := by
    have : (2 * m) * (2 * m - 1) ≤ (2 * m) * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hdvd_iff : (2 * m) ∣ (n - (2 * m) * (2 * m - 1) / 2) ↔ n % (2 * m) = m := by
    rw [htri_val]
    have hmod_tri : (m * (2 * m - 1)) % (2 * m) = m := by
      have heq : m * (2 * m - 1) = (2 * m) * (m - 1) + m := by
        zify [hm, show 1 ≤ 2 * m by omega]; ring
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro ⟨q, hq⟩
      have hn : n = (2 * m) * q + m * (2 * m - 1) := by omega
      rw [hn, Nat.mul_add_mod, hmod_tri]
    · intro hmod
      set q := n / (2 * m)
      have h1 : n = (2 * m) * q + m := by
        have hdm := (Nat.div_add_mod n (2 * m)).symm
        rw [hmod] at hdm
        exact hdm
      have h2 : m * (2 * m - 1) = (2 * m) * (m - 1) + m := by
        zify [hm, show 1 ≤ 2 * m by omega]; ring
      have hsub_le : m * (2 * m - 1) ≤ n := by rw [← htri_val]; exact hle
      have hge : m - 1 ≤ q := by nlinarith
      refine ⟨q - (m - 1), ?_⟩
      zify [hsub_le, hge]
      have h1z : (n : ℤ) = (2 * m : ℤ) * q + m := by exact_mod_cast h1
      have h2z : ((m * (2 * m - 1) : ℕ) : ℤ) = (2 * m : ℤ) * ((m - 1 : ℕ) : ℤ) + m := by
        exact_mod_cast h2
      linarith
  simp only [show 1 ≤ 2 * m by omega, htri, true_and, hdvd_iff]
  split_ifs with h <;> simp [h]

private lemma isTwoOctagons_iff_T (n : ℕ) :
    isTwoOctagons n ↔
      10 ≤ n ∧
      T237048 n 2 = 0 ∧
      T237048 n 3 = 0 ∧
      T237048 n 4 = 1 ∧
      ∀ k ∈ Finset.Icc 5 (rowLen n), T237048 n k = 0 := by
  unfold isTwoOctagons
  rw [four_le_rowLen_iff]
  constructor
  · rintro ⟨hn10, hpos, hzero⟩
    have hw1 : width249223 n 1 = 1 := width_one_eq (by omega)
    have hw2_pos : 0 < width249223 n 2 := hpos 2 (by decide)
    have hw3_pos : 0 < width249223 n 3 := hpos 3 (by decide)
    have hw4_zero : width249223 n 4 = 0 := hzero 4 (Finset.mem_Icc.mpr ⟨le_rfl, (four_le_rowLen_iff n).mpr hn10⟩)
    have hw2 : width249223 n 2 = 1 - (T237048 n 2 : ℤ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, width_succ, hw1]; norm_num; ring
    have hT2 : T237048 n 2 = 0 := by
      rcases T237048_val_le_one n 2 with h | h <;> omega
    have hw2_eq : width249223 n 2 = 1 := by omega
    have hw3 : width249223 n 3 = 1 + (T237048 n 3 : ℤ) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, width_succ, hw2_eq]; norm_num
    have hw4 : width249223 n 4 = 1 + (T237048 n 3 : ℤ) - (T237048 n 4 : ℤ) := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, width_succ, hw3]; norm_num; ring
    have hT3 : T237048 n 3 = 0 := by
      rcases T237048_val_le_one n 3 with h3 | h3 <;> rcases T237048_val_le_one n 4 with h4 | h4 <;> omega
    have hT4 : T237048 n 4 = 1 := by
      rcases T237048_val_le_one n 4 with h4 | h4 <;> omega
    refine ⟨hn10, hT2, hT3, hT4, fun k hk => ?_⟩
    have hk_ge5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ rowLen n := (Finset.mem_Icc.mp hk).2
    have hwk : width249223 n k = 0 := hzero k (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩)
    have hwk1 : width249223 n (k - 1) = 0 := hzero (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep := width_succ n (k - 1)
    rw [show k - 1 + 1 = k by omega, hwk, hwk1, zero_add] at hstep
    split_ifs at hstep <;> omega
  · rintro ⟨hn10, hT2, hT3, hT4, hTrest⟩
    have hw1 : width249223 n 1 = 1 := width_one_eq (by omega)
    have hw2 : width249223 n 2 = 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, width_succ, hw1, hT2]; norm_num
    have hw3 : width249223 n 3 = 1 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, width_succ, hw2, hT3]; norm_num
    have hw4 : width249223 n 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, width_succ, hw3, hT4]; norm_num
    refine ⟨hn10, ?_, ?_⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk3 : k ≤ 3 := (Finset.mem_Icc.mp hk).2
      interval_cases k <;> omega
    · intro k hk
      have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkle : k ≤ rowLen n := (Finset.mem_Icc.mp hk).2
      have hzero_aux : ∀ d : ℕ, 4 + d ≤ rowLen n → width249223 n (4 + d) = 0 := by
        intro d
        induction d with
        | zero => intro _; exact hw4
        | succ d ih =>
          intro hd
          rw [show 4 + (d + 1) = (4 + d) + 1 by omega, width_succ, ih (by omega),
            hTrest (4 + d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
          norm_num
      have := hzero_aux (k - 4) (by omega)
      rwa [show 4 + (k - 4) = k by omega] at this

private lemma conj1 (n : ℕ) (h : isTwoOctagons n) :
    ∀ k ∈ Finset.Icc 1 3, width249223 n k = 1 := by
  rcases (isTwoOctagons_iff_T n).mp h with ⟨hn10, hT2, hT3, _, _⟩
  have hw1 : width249223 n 1 = 1 := width_one_eq (by omega)
  have hw2 : width249223 n 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, width_succ, hw1, hT2]; norm_num
  have hw3 : width249223 n 3 = 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, width_succ, hw2, hT3]; norm_num
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk3 : k ≤ 3 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> assumption

private lemma conj2 (n : ℕ) :
    isTwoOctagons n ↔ ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ n = 2 * p := by
  rw [isTwoOctagons_iff_T]
  constructor
  · rintro ⟨hn10, hT2, hT3, hT4, hTrest⟩
    have h4mod : n % 4 = 2 := by
      have := (T237048_even_iff (n := n) (m := 2) (by decide) (by omega)).mp hT4
      exact this
    have h3ndvd : ¬ (3 ∣ n) := by
      intro hdvd
      have := (T237048_odd_iff (n := n) (k := 3) (by decide) (by decide) (by omega)).mpr hdvd
      omega
    set m := n / 2
    have hnm : n = 2 * m := by omega
    have hm5 : 5 ≤ m := by omega
    have hmodd : m % 2 = 1 := by omega
    have hm3 : ¬ (3 ∣ m) := fun hd => h3ndvd (by rw [hnm]; exact dvd_mul_of_dvd_right hd 2)
    refine ⟨m, ?_, by omega, hnm⟩
    by_contra hnotp
    have hmne1 : m ≠ 1 := by omega
    set p := m.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime hmne1
    have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
    have hp_sq : p * p ≤ m := by
      have := Nat.minFac_sq_le_self (by omega : 0 < m) hnotp
      simpa [sq] using this
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hp_ne2 : p ≠ 2 := by
      intro h2; rw [h2] at hp_dvd_m; omega
    have hp_ne3 : p ≠ 3 := by
      intro h3; rw [h3] at hp_dvd_m; exact hm3 hp_dvd_m
    have hp_ge5 : 5 ≤ p := by
      have : p ≠ 4 := fun h4 => by rw [h4] at hp_prime; norm_num at hp_prime
      omega
    have hp_odd : p % 2 = 1 := by
      have := hp_prime.eq_two_or_odd
      omega
    have hp_tri : p * (p + 1) / 2 ≤ n := by
      have h1 : p * (p + 1) ≤ 2 * (p * p) := by nlinarith
      omega
    have hp_le_row : p ≤ rowLen n := (tri_le_iff_le_rowLen n p).mp hp_tri
    have hTp1 : T237048 n p = 1 :=
      (T237048_odd_iff (by omega) hp_odd hp_tri).mpr (by rw [hnm]; exact dvd_mul_of_dvd_right hp_dvd_m 2)
    have hTp0 : T237048 n p = 0 := hTrest p (Finset.mem_Icc.mpr ⟨hp_ge5, hp_le_row⟩)
    omega
  · rintro ⟨p, hp_prime, hp3, rfl⟩
    have hp5 : 5 ≤ p := by
      have : p ≠ 4 := fun h4 => by rw [h4] at hp_prime; norm_num at hp_prime
      omega
    have hp_odd : p % 2 = 1 := by
      have := hp_prime.eq_two_or_odd; omega
    have hT2 : T237048 (2 * p) 2 = 0 := by
      rcases T237048_val_le_one (2 * p) 2 with h | h
      · exact h
      · have hmod := (T237048_even_iff (n := 2 * p) (m := 1) (by decide) (by omega)).mp h
        omega
    have hT3 : T237048 (2 * p) 3 = 0 := by
      rcases T237048_val_le_one (2 * p) 3 with h | h
      · exact h
      · have hdvd := (T237048_odd_iff (n := 2 * p) (k := 3) (by decide) (by decide) (by omega)).mp h
        have h3p : 3 ∣ p := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) hdvd)
        have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).mp h3p
        omega
    have hT4 : T237048 (2 * p) 4 = 1 :=
      (T237048_even_iff (n := 2 * p) (m := 2) (by decide) (by omega)).mpr (by omega)
    refine ⟨by omega, hT2, hT3, hT4, fun k hk => ?_⟩
    have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkle : k ≤ rowLen (2 * p) := (Finset.mem_Icc.mp hk).2
    have htri : k * (k + 1) / 2 ≤ 2 * p := (tri_le_iff_le_rowLen (2 * p) k).mpr hkle
    have htri2 : k * (k + 1) ≤ 4 * p := by
      have hev : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (k + 1), by rw [hm]; ring⟩
        · exact ⟨k * (m + 1), by rw [hm]; ring⟩
      have := Nat.mul_div_cancel' hev
      omega
    rcases T237048_val_le_one (2 * p) k with h0 | h1
    · exact h0
    · exfalso
      by_cases hkodd : k % 2 = 1
      · have hdvd : k ∣ 2 * p := (T237048_odd_iff (by omega) hkodd htri).mp h1
        have hcop : Nat.Coprime k 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hkodd)
        have hkp : k ∣ p := hcop.dvd_of_dvd_mul_left hdvd
        rcases hp_prime.eq_one_or_self_of_dvd k hkp with h | h
        · omega
        · subst h; nlinarith
      · set r := k / 2
        have hr3 : 3 ≤ r := by omega
        have hkeq : k = 2 * r := by omega
        rw [hkeq] at h1 htri
        have hmod : (2 * p) % (2 * r) = r := (T237048_even_iff (by omega) htri).mp h1
        have hdm := Nat.div_add_mod (2 * p) (2 * r)
        rw [hmod] at hdm
        have hreven : r % 2 = 0 := by
          have : 2 * p = 2 * (r * ((2 * p) / (2 * r))) + r := by linarith
          omega
        set s := r / 2
        have hs2 : 2 ≤ s := by omega
        have hreq : r = 2 * s := by omega
        have hsp : s ∣ p := by
          refine ⟨2 * ((2 * p) / (2 * r)) + 1, ?_⟩
          nlinarith
        rcases hp_prime.eq_one_or_self_of_dvd s hsp with h | h
        · omega
        · subst h; nlinarith

private lemma main_proof :
    (∀ n : ℕ, isTwoOctagons n → ∀ k ∈ Finset.Icc 1 3, width249223 n k = 1) ∧
    (∀ n : ℕ, isTwoOctagons n ↔ ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ n = 2 * p) :=
  ⟨conj1, conj2⟩

end OMA.S_oeis_a362866.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a362866.main :=
  OMA.S_oeis_a362866.Proof.main_proof
