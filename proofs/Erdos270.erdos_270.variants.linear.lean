import FormalConjectures.ErdosProblems.«270»

/-! The factorial ratios form a Cantor series. Multiplying by a suitable
denominator leaves a positive tail strictly smaller than one. -/

open Finset

def dd (n : ℕ) : ℕ := ∏ i ∈ Icc (n + 1) (n + n), i

lemma dd_pos (n : ℕ) : 0 < dd n := prod_pos fun i hi => by simp at hi; omega

lemma dd_fac (n : ℕ) : n.factorial * dd n = (n + n).factorial := by
  rw [← prod_Ico_id_eq_factorial n, ← prod_Ico_id_eq_factorial (n + n), dd,
    ← Ico_add_one_right_eq_Icc, prod_Ico_consecutive _ (by omega) (by omega)]

lemma dd_succ (n : ℕ) : dd (n + 1) = dd n * (4 * n + 2) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n + 1))
  rw [dd_fac, show n + 1 + (n + 1) = n + n + 1 + 1 by omega, Nat.factorial_succ (n + n + 1),
    Nat.factorial_succ (n + n), Nat.factorial_succ n, ← dd_fac n]
  ring

lemma dd_dvd {m n : ℕ} (h : m ≤ n) : dd m ∣ dd n := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [dd_succ]; exact ih.trans (dvd_mul_right _ _)

lemma dd_geom (n j r : ℕ) (hr : r ≤ 4 * n + 2) : dd n * r ^ j ≤ dd (n + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, dd_succ]
    exact Nat.mul_le_mul ih (by omega)

noncomputable def tt (i : ℕ) : ℝ := (dd (i + 1) : ℝ)⁻¹

lemma tt_bd (n j r : ℕ) (hr0 : 0 < r) (hr : r ≤ 4 * n + 2) :
    (dd n : ℝ) * tt (n + j) ≤ (1 / (r : ℝ)) ^ (j + 1) := by
  have : (dd n : ℝ) * (r : ℝ) ^ (j + 1) ≤ dd (n + j + 1) := by
    exact_mod_cast dd_geom n (j + 1) r hr
  rw [tt, div_pow, one_pow, ← div_eq_mul_inv,
    div_le_div_iff₀ (by exact_mod_cast dd_pos _) (by positivity)]
  simpa using this

lemma tt_sum : Summable tt := by
  have : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine this.of_nonneg_of_le (fun j => by unfold tt; positivity) fun j => ?_
  simpa [show dd 0 = 1 by simp [dd]] using tt_bd 0 j 2 (by decide) (by decide)

lemma tt_series : Erdos270.series id = ∑' i, tt i := by
  simp [Erdos270.series, tt, dd, Nat.add_assoc]

theorem OMA.solution : type_of% @Erdos270.erdos_270.variants.linear := by
  rintro ⟨a, ha⟩
  have hn := a.den_pos
  obtain ⟨u, hu⟩ : a.den ∣ dd a.den :=
    (show a.den ∣ a.den + a.den from ⟨2, by omega⟩).trans
      (dvd_prod_of_mem (fun i : ℕ => i) (mem_Icc.2 ⟨by omega, le_rfl⟩))
  have hD : (0 : ℝ) < dd a.den := by exact_mod_cast dd_pos _
  have hb (j : ℕ) := tt_bd a.den j 4 (by decide) (by omega)
  have hg : Summable fun j : ℕ => (1 / 4 : ℝ) ^ (j + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hnn (j : ℕ) : 0 ≤ (dd a.den : ℝ) * tt (a.den + j) := by unfold tt; positivity
  have hs := hg.of_nonneg_of_le hnn hb
  have h1 : ∑' j, (dd a.den : ℝ) * tt (a.den + j) < 1 :=
    (hs.tsum_le_tsum hb hg).trans_lt (by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one] <;> norm_num)
  have h0 := hs.tsum_pos hnn 0 (mul_pos hD (inv_pos.2 (by exact_mod_cast dd_pos _)))
  obtain ⟨M, hM⟩ : ∑ i ∈ range a.den, (dd a.den : ℝ) * tt i ∈ (Int.castRingHom ℝ).range :=
    sum_mem fun i hi => ⟨(dd a.den / dd (i + 1) : ℕ), by
      rw [eq_intCast, Int.cast_natCast, Nat.cast_div (dd_dvd (mem_range.1 hi) : dd (i + 1) ∣ _)
        (by exact_mod_cast (dd_pos (i + 1)).ne')]
      rfl⟩
  have hsp := (tt_sum.mul_left (dd a.den : ℝ)).sum_add_tsum_nat_add a.den
  simp only [add_comm _ a.den, tsum_mul_left, ← tt_series, ← ha] at hsp
  have h := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num a)
  have h' : (dd a.den : ℝ) = a.den * u := by exact_mod_cast hu
  push_cast at h
  rw [tsum_mul_left] at h0 h1
  rw [eq_intCast] at hM
  have key : (dd a.den : ℝ) * ∑' j, tt (a.den + j) = ((u * a.num - M : ℤ) : ℝ) := by
    push_cast
    linear_combination hsp + hM + (a : ℝ) * h' + (u : ℝ) * h
  rw [key] at h0 h1
  have := Int.cast_pos.1 h0
  have : u * a.num - M < 1 := by exact_mod_cast h1
  omega
