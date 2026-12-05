import FormalConjectures.ErdosProblems.«408»

/-! The corrected totient height is additive, which controls the lower bound. -/

open Erdos408

lemma OMA.totient_hit (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, 1 ≤ k ∧ Nat.totient^[k] m = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 1
    · subst m
      exact ⟨1, le_rfl, by simp⟩
    have hgt : 1 < m := by omega
    obtain ⟨k, hk, hiter⟩ := ih m.totient (Nat.totient_lt m hgt) (Nat.totient_pos.mpr hm)
    exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply, hiter]⟩

lemma OMA.totient_height_spec (m : ℕ) (hm : 0 < m) :
    1 ≤ f m ∧ Nat.totient^[f m] m = 1 :=
  Nat.sInf_mem (OMA.totient_hit m hm)

lemma OMA.totient_step (m : ℕ) (hm : 2 < m) : f m = f m.totient + 1 := by
  have hm0 : 0 < m := by omega
  have hp0 : 0 < m.totient := Nat.totient_pos.mpr hm0
  have hp1 : m.totient ≠ 1 := by
    intro h
    rcases Nat.totient_eq_one_iff.mp h with h | h <;> omega
  obtain ⟨hpos, hφ⟩ := OMA.totient_height_spec m.totient hp0
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, by rw [Function.iterate_succ_apply, hφ]⟩
  · refine le_csInf (OMA.totient_hit m hm0) ?_
    rintro (k | k) ⟨hk, hiter⟩
    · omega
    · have htail : Nat.totient^[k] m.totient = 1 := by
        simpa only [Function.iterate_succ_apply] using hiter
      exact Nat.succ_le_succ (Nat.sInf_le ⟨Nat.pos_of_ne_zero (by rintro rfl; exact hp1 htail), htail⟩)

noncomputable def OMA.corrected_height (m : ℕ) : ℕ :=
  f m - if Odd m then 1 else 0

lemma OMA.corrected_one : OMA.corrected_height 1 = 0 := by
  norm_num [OMA.corrected_height, f_one, Nat.odd_iff]

lemma OMA.corrected_two : OMA.corrected_height 2 = 1 := by
  norm_num [OMA.corrected_height, f_two, Nat.odd_iff]

lemma OMA.corrected_step (m : ℕ) (hm : 0 < m) :
    OMA.corrected_height m = OMA.corrected_height m.totient + if Even m then 1 else 0 := by
  by_cases h1 : m = 1
  · subst m
    simp [OMA.corrected_one]
  by_cases h2 : m = 2
  · subst m
    simp [OMA.corrected_one, OMA.corrected_two]
  have hgt : 2 < m := by omega
  by_cases hm : Even m <;>
    simp [OMA.corrected_height, OMA.totient_step m hgt, hm, Nat.totient_even hgt, ← Nat.not_even_iff_odd]

lemma OMA.corrected_mul (z a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hz : a * b = z) :
    OMA.corrected_height (a * b) = OMA.corrected_height a + OMA.corrected_height b := by
  induction z using Nat.strong_induction_on generalizing a b with
  | h z ih =>
    have smaller (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u * v < z) :
        OMA.corrected_height (u * v) = OMA.corrected_height u + OMA.corrected_height v :=
      ih (u * v) huv u v hu hv rfl
    have primeStep (p b : ℕ) (hp : p.Prime) (hb : 0 < b) (hz : p * b ≤ z) :
        OMA.corrected_height (p * b) = OMA.corrected_height p + OMA.corrected_height b := by
      have hφ := (Nat.totient_lt _ (hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hb))).trans_le hz
      have hφb : 0 < b.totient := Nat.totient_pos.mpr hb
      rw [OMA.corrected_step _ (Nat.mul_pos hp.pos hb), OMA.corrected_step b hb]
      by_cases hdiv : p ∣ b
      on_goal 1 => rw [Nat.totient_mul_of_prime_of_dvd hp hdiv] at *; rw [smaller p _ hp.pos hφb hφ]
      on_goal 2 =>
        rw [Nat.totient_mul_of_prime_of_not_dvd hp hdiv] at *
        rw [smaller _ _ (Nat.sub_pos_of_lt hp.one_lt) hφb hφ, OMA.corrected_step p hp.pos,
          Nat.totient_prime hp]
      all_goals
        rcases hp.eq_two_or_odd with rfl | ho <;>
          simp only [Nat.even_mul] <;> simp only [Nat.even_iff, true_or, ↓reduceIte] <;> split_ifs <;> omega
    by_cases ha1 : a = 1
    · simp [ha1, OMA.corrected_one]
    obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd ha1
    have hd := Nat.pos_of_mul_pos_left ha
    subst hz
    rw [mul_assoc, primeStep p _ hp (Nat.mul_pos hd hb) (mul_assoc _ _ _).ge,
      smaller d b hd hb (by rw [mul_assoc]; exact lt_mul_left (Nat.mul_pos hd hb) hp.one_lt),
      primeStep p d hp hd (Nat.le_mul_of_pos_right _ hb), add_assoc]

lemma OMA.corrected_exponential (m : ℕ) (hm : 0 < m) :
    m ≤ 3 ^ OMA.corrected_height m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · simp [hm1, OMA.corrected_one]
    obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd hm1
    have hd := Nat.pos_of_mul_pos_left hm
    by_cases hd1 : d = 1
    · subst d
      by_cases hp2 : p = 2
      · simp [hp2, OMA.corrected_two]
      obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp (hp.even_sub_one hp2)
      have := ih t (by omega) (by have := hp.one_lt; omega)
      rw [mul_one, OMA.corrected_step p hp.pos, Nat.totient_prime hp, ht,
        OMA.corrected_mul _ 2 t (by decide) (by omega) rfl, OMA.corrected_two,
        if_neg (hp.even_iff.not.2 hp2), add_zero, add_comm, pow_succ]
      omega
    rw [OMA.corrected_mul _ p d hp.pos hd rfl, pow_add]
    exact Nat.mul_le_mul (ih p (lt_mul_right hp.pos (by omega)) hp.pos)
      (ih d (lt_mul_left hd hp.one_lt) hd)

lemma OMA.even_totient_le (m : ℕ) (hm : 0 < m) (he : Even m) :
    2 * m.totient ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp he
    have htpos : 0 < t := by omega
    have htl : t < m := by omega
    by_cases hte : Even t
    · have h := ih t htl htpos hte
      rw [ht, Nat.totient_two_mul_of_even hte]
      omega
    · rw [ht, Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.mp hte)]
      exact Nat.mul_le_mul_left _ (Nat.totient_le _)

lemma OMA.totient_even_power (m : ℕ) (hm : 0 < m) (he : Even m) :
    2 ^ f m ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm2 : m = 2
    · simp [hm2, f_two]
    have hgt : 2 < m := by
      obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp he
      omega
    have hφp : 0 < m.totient := Nat.totient_pos.mpr hm
    have hφ := ih m.totient (Nat.totient_lt m (by omega)) hφp (Nat.totient_even hgt)
    rw [OMA.totient_step m hgt, pow_succ']
    exact (Nat.mul_le_mul_left 2 hφ).trans (OMA.even_totient_le m hm he)

theorem OMA.solution : type_of% @Erdos408.erdos_408.variants.pillai := by
  intro n hn
  have hnpos : 0 < n := by omega
  have hfpos : 1 ≤ f n := (OMA.totient_height_spec n hnpos).1
  let k := f n - 1
  have hk : k + 1 = f n := by dsimp only [k]; omega
  have hupper : 2 ^ k ≤ n := by
    by_cases he : Even n
    · exact (Nat.pow_le_pow_right (by decide) (show k ≤ f n by omega)).trans
        (OMA.totient_even_power n hnpos he)
    · have hgt : 2 < n := hn.lt_of_ne (by rintro rfl; exact he even_two)
      have hk_eq : k = f n.totient := by
        dsimp only [k]
        rw [OMA.totient_step n hgt, Nat.add_sub_cancel]
      rw [hk_eq]
      exact (OMA.totient_even_power n.totient (Nat.totient_pos.mpr hnpos)
        (Nat.totient_even hgt)).trans (Nat.totient_le _)
  have hlower : n ≤ 2 * 3 ^ k := by
    by_cases he : Even n
    · obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp he
      have htpos : 0 < t := by omega
      have hcf : OMA.corrected_height n = f n := by
        simp only [OMA.corrected_height, if_neg (Nat.not_odd_iff_even.mpr he), Nat.sub_zero]
      have hct : k = OMA.corrected_height t := by
        dsimp only [k]
        rw [← hcf, ht, OMA.corrected_mul _ 2 t (by decide) htpos rfl, OMA.corrected_two]
        omega
      rw [ht, hct]
      exact Nat.mul_le_mul_left 2 (OMA.corrected_exponential t htpos)
    · have hc : OMA.corrected_height n = k := by
        simp only [OMA.corrected_height, if_pos (Nat.not_even_iff_odd.mp he), k]
      have h : n ≤ 3 ^ k := hc ▸ OMA.corrected_exponential n hnpos
      exact h.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnpos' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  constructor
  · have hcast : (n : ℝ) ≤ (2 : ℝ) * (3 : ℝ) ^ k := by exact_mod_cast hlower
    have hlog := Real.log_le_log hnpos' hcast
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (3 : ℝ) ^ k ≠ 0),
      Real.log_pow] at hlog
    have hratio : (Real.log n - Real.log 2) / Real.log 3 ≤ (k : ℝ) :=
      (div_le_iff₀ hlog3).mpr (by linarith)
    exact (Nat.succ_le_succ (Nat.floor_le_of_le hratio)).trans_eq hk
  · have hcast : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hupper
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k) hcast
    rw [Real.log_pow] at hlog
    have hratio : (k : ℝ) ≤ Real.log n / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
    exact hk.symm.trans_le (Nat.succ_le_succ (Nat.le_floor hratio))