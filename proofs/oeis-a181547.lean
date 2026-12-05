import OMAStatements.S_oeis_a181547

namespace OMA.S_oeis_a181547

open Filter Topology

private lemma target_eq_goldenRatio_pow (L : ℕ) :
    ((Nat.fib L : ℝ) * Real.sqrt 5 + lucas L) / 2 = Real.goldenRatio ^ L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    match L with
    | 0 => simp [lucas]
    | 1 => simp [lucas, Real.goldenRatio]; ring
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have hfib : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have hfib3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have hluc : lucas (k + 2) = lucas k + lucas (k + 1) := by
        unfold lucas
        push_cast [hfib, hfib3]
        ring
      have hphi : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
        have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
        calc Real.goldenRatio ^ (k + 2)
            = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [hsq]
          _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
      rw [hphi, ← h1, ← h2, hluc]
      push_cast [hfib]
      ring

private lemma F_zero (n : ℕ) : F n 0 = n / 2 + 1 := by
  simp [F]

private lemma tendsto_L_zero :
    Tendsto (fun n : ℕ => (F (n + 1) 0 : ℝ) / (F n 0 : ℝ)) atTop (𝓝 1) := by
  have h1 : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) ≤ (F (n + 1) 0 : ℝ) / (F n 0 : ℝ) ∧
      (F (n + 1) 0 : ℝ) / (F n 0 : ℝ) ≤ 1 + 2 / (n : ℝ) := by
    intro n hn
    simp only [F_zero]
    have hpos : (0 : ℝ) < ((n / 2 + 1 : ℕ) : ℝ) := by positivity
    have hle1 : n / 2 + 1 ≤ (n + 1) / 2 + 1 := by omega
    have hle2 : (n + 1) / 2 + 1 ≤ (n / 2 + 1) + 1 := by omega
    have h3 : n ≤ 2 * (n / 2 + 1) := by omega
    constructor
    · rw [le_div_iff₀ hpos, one_mul]
      exact_mod_cast hle1
    · rw [div_le_iff₀ hpos]
      have hn0 : (0 : ℝ) < n := by positivity
      have hle2' : (((n + 1) / 2 + 1 : ℕ) : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hle2
      have h3' : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h3
      have h4 : (1 : ℝ) ≤ (2 / (n : ℝ)) * ((n / 2 + 1 : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn0, one_mul]
        linarith
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      have : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using this)
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (h1 n hn).1)
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (h1 n hn).2)

private lemma choose_step_n {n k : ℕ} (hk : 2 * k ≤ n) :
    ((n + 1 - 2 * k : ℕ) : ℝ) * (((n + 1 - k).choose k : ℕ) : ℝ) =
      ((n + 1 - k : ℕ) : ℝ) * (((n - k).choose k : ℕ) : ℝ) := by
  have hnat : (n + 1 - 2 * k) * (n + 1 - k).choose k = (n + 1 - k) * (n - k).choose k := by
    have h1 : n + 1 - k = (n - k) + 1 := by omega
    have h2 : n + 1 - 2 * k = (n - k - k) + 1 := by omega
    rw [h1, h2]
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k + 1)
    have hsub : n - k + 1 - k = (n - k - k) + 1 := by omega
    rw [hsub] at hfac2
    have hmul : ((n - k + 1).choose k * k.factorial * ((n - k - k) + 1).factorial) * (n - k).factorial =
        ((n - k).choose k * k.factorial * (n - k - k).factorial) * (n - k + 1).factorial := by
      rw [hfac2, hfac1]; ring
    rw [Nat.factorial_succ (n - k - k), Nat.factorial_succ (n - k)] at hmul
    have hpos : 0 < k.factorial * (n - k - k).factorial * (n - k).factorial := by positivity
    have hmul' : ((n - k - k + 1) * (n - k + 1).choose k) * (k.factorial * (n - k - k).factorial * (n - k).factorial) =
        ((n - k + 1) * (n - k).choose k) * (k.factorial * (n - k - k).factorial * (n - k).factorial) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right hpos hmul'
  exact_mod_cast hnat

private lemma choose_step_k {n k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * (((n - (k + 1)).choose (k + 1) : ℕ) : ℝ) =
      (((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ)) * (((n - k).choose k : ℕ) : ℝ) := by
  have hnat : ((k + 1) * (n - k)) * (n - (k + 1)).choose (k + 1) =
      ((n - 2 * k) * (n - 2 * k - 1)) * (n - k).choose k := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n - (k + 1))
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k)
    have hs1 : n - k = (n - (k + 1)) + 1 := by omega
    have hs2 : n - k - k = (n - (k + 1) - (k + 1)) + 2 := by omega
    have hs3 : n - 2 * k = (n - (k + 1) - (k + 1)) + 2 := by omega
    have hs4 : n - 2 * k - 1 = (n - (k + 1) - (k + 1)) + 1 := by omega
    have hmul : ((n - (k + 1)).choose (k + 1) * (k + 1).factorial * (n - (k + 1) - (k + 1)).factorial) *
        ((n - k) * ((n - 2 * k) * (n - 2 * k - 1))) =
        ((n - k).choose k * k.factorial * (n - k - k).factorial) * ((n - 2 * k) * (n - 2 * k - 1)) := by
      rw [hfac1, hfac2, hs1, Nat.factorial_succ (n - (k + 1))]
      ring
    rw [Nat.factorial_succ k, hs2, Nat.factorial_succ, Nat.factorial_succ] at hmul
    rw [← hs3, ← hs4] at hmul
    have hpos : 0 < k.factorial * (n - (k + 1) - (k + 1)).factorial * ((n - 2 * k) * (n - 2 * k - 1)) := by
      have : 0 < n - 2 * k := by omega
      have : 0 < n - 2 * k - 1 := by omega
      positivity
    have hmul' : (((k + 1) * (n - k)) * (n - (k + 1)).choose (k + 1)) *
        (k.factorial * (n - (k + 1) - (k + 1)).factorial * ((n - 2 * k) * (n - 2 * k - 1))) =
        (((n - 2 * k) * (n - 2 * k - 1)) * (n - k).choose k) *
        (k.factorial * (n - (k + 1) - (k + 1)).factorial * ((n - 2 * k) * (n - 2 * k - 1))) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right hpos hmul'
  exact_mod_cast hnat

private noncomputable def alpha : ℝ := (5 - Real.sqrt 5) / 10

private lemma sqrt5_bounds : (22 : ℝ) / 10 < Real.sqrt 5 ∧ Real.sqrt 5 < (23 : ℝ) / 10 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma alpha_bounds : (27 : ℝ) / 100 < alpha ∧ alpha < (28 : ℝ) / 100 := by
  unfold alpha
  have ⟨h1, h2⟩ := sqrt5_bounds
  constructor <;> linarith

private lemma alpha_sq : 5 * alpha ^ 2 - 5 * alpha + 1 = 0 := by
  unfold alpha
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma alpha_ratio : (1 - alpha) / (1 - 2 * alpha) = Real.goldenRatio := by
  unfold alpha Real.goldenRatio
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : (1 - 2 * ((5 - Real.sqrt 5) / 10) : ℝ) ≠ 0 := by
    have ⟨h1, _⟩ := sqrt5_bounds; linarith
  rw [div_eq_iff hne]
  nlinarith

private lemma step_down_left {n : ℕ} {k a : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hka : k ≤ a) (ha : 2 * a ≤ n)
    (hstep : ∀ j : ℕ, k ≤ j → j < a → (((n - j).choose j : ℕ) : ℝ) ≤ r * (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ)) :
    (((n - k).choose k : ℕ) : ℝ) ≤ r ^ (a - k) * (((n - a).choose a : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hka
  clear hka
  rw [Nat.add_sub_cancel_left]
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have h1 := hstep k (le_refl k) (by omega)
    have h2 := ih (k := k + 1) (by omega) (fun j hj1 hj2 => hstep j (by omega) (by omega))
    have heq : k + (m + 1) = (k + 1) + m := by omega
    rw [heq]
    calc (((n - k).choose k : ℕ) : ℝ)
        ≤ r * (((n - (k + 1)).choose (k + 1) : ℕ) : ℝ) := h1
      _ ≤ r * (r ^ m * (((n - (k + 1 + m)).choose (k + 1 + m) : ℕ) : ℝ)) := by gcongr
      _ = r ^ (m + 1) * (((n - (k + 1 + m)).choose (k + 1 + m) : ℕ) : ℝ) := by rw [pow_succ']; ring

private lemma step_down_right {n : ℕ} {a k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hak : a ≤ k) (hk : 2 * k ≤ n)
    (hstep : ∀ j : ℕ, a ≤ j → j < k → (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) ≤ r * (((n - j).choose j : ℕ) : ℝ)) :
    (((n - k).choose k : ℕ) : ℝ) ≤ r ^ (k - a) * (((n - a).choose a : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hak
  clear hak
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hstep (a + m) (by omega) (by omega)
    have h2 := ih (by omega) (fun j hj1 hj2 => hstep j hj1 (by omega))
    have heq : a + (m + 1) = (a + m) + 1 := by omega
    rw [heq]
    calc (((n - (a + m + 1)).choose (a + m + 1) : ℕ) : ℝ)
        ≤ r * (((n - (a + m)).choose (a + m) : ℕ) : ℝ) := h1
      _ ≤ r * (r ^ m * (((n - a).choose a : ℕ) : ℝ)) := by gcongr
      _ = r ^ (m + 1) * (((n - a).choose a : ℕ) : ℝ) := by rw [pow_succ']; ring

private lemma left_ratio_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ, (j : ℝ) ≤ (alpha - δ / 2) * (n : ℝ) →
      (((n - j).choose j : ℕ) : ℝ) ≤ (1 / (1 + δ / 2)) * (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) := by
  have ⟨ha1, ha2⟩ := alpha_bounds
  let N := Nat.ceil (100 / δ) + 20
  refine ⟨N, fun n hn j hj => ?_⟩
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
  have hnR : 100 / δ + 19 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (100 / δ) : ℝ) + 20 ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 100 / δ ≤ (Nat.ceil (100 / δ) : ℝ) := Nat.le_ceil _
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2j : 2 * (j + 1) ≤ n := by
    have : 2 * ((j : ℝ) + 1) ≤ (n : ℝ) := by nlinarith only [hj, ha2, hδ0, hn20]
    exact_mod_cast this
  have hstep := choose_step_k h2j
  have hcast1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hcast2 : ((n - 2 * j : ℕ) : ℝ) = (n : ℝ) - 2 * (j : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast3 : ((n - 2 * j - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), hcast2]; norm_num
  have hcastj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2, hcast3, hcastj1] at hstep
  have hpoly : (1 + δ / 2) * (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) ≤
      ((n : ℝ) - 2 * (j : ℝ)) * ((n : ℝ) - 2 * (j : ℝ) - 1) := by
    let x : ℝ := (j : ℝ) / (n : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx_le : x ≤ alpha - δ / 2 := (div_le_iff₀ hn_pos).mpr hj
    have hq : 5 * x ^ 2 - 5 * x + 1 ≥ δ := by
      have hfac : 5 * x ^ 2 - 5 * x + 1 = 5 * (alpha - x) * ((1 - alpha) - x) := by
        linarith [alpha_sq]
      rw [hfac]
      have h1 : δ / 2 ≤ alpha - x := by linarith
      have h2 : (44 : ℝ) / 100 ≤ (1 - alpha) - x := by linarith
      have h3 : 5 * (δ / 2) * ((44 : ℝ) / 100) ≤ 5 * (alpha - x) * ((1 - alpha) - x) := by
        gcongr; linarith
      linarith
    have hx1 : x * (1 - x) ≤ 1 / 4 := by nlinarith only [sq_nonneg (x - 1 / 2)]
    have hmain : (1 - 2 * x) ^ 2 - (1 + δ / 2) * (x * (1 - x)) ≥ 7 * δ / 8 := by
      have hdx : (δ / 2) * (x * (1 - x)) ≤ δ / 8 := by nlinarith only [hδ0, hx1]
      linarith [hq, hdx]
    have hj_eq : (j : ℝ) = x * (n : ℝ) := (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hj_eq]
    have hdn : 100 ≤ δ * (n : ℝ) := by
      have hdiv : 100 / δ ≤ (n : ℝ) := by linarith
      have := (div_le_iff₀ hδ0).mp hdiv
      linarith
    have hdiff : ((n : ℝ) - 2 * (x * (n : ℝ))) * ((n : ℝ) - 2 * (x * (n : ℝ)) - 1) -
        (1 + δ / 2) * ((x * (n : ℝ) + 1) * ((n : ℝ) - x * (n : ℝ))) =
        ((1 - 2 * x) ^ 2 - (1 + δ / 2) * (x * (1 - x))) * (n : ℝ) ^ 2 -
          ((1 - 2 * x) + (1 + δ / 2) * (1 - x)) * (n : ℝ) := by ring
    have hlin : (1 - 2 * x) + (1 + δ / 2) * (1 - x) ≤ 3 := by nlinarith only [hx0, hδ0, hδ1]
    have hsq_ge : 3 * (n : ℝ) ≤ ((1 - 2 * x) ^ 2 - (1 + δ / 2) * (x * (1 - x))) * (n : ℝ) ^ 2 := by
      nlinarith only [hmain, hdn, hn_pos]
    have hlin_n : ((1 - 2 * x) + (1 + δ / 2) * (1 - x)) * (n : ℝ) ≤ 3 * (n : ℝ) := by
      nlinarith only [hlin, hn_pos]
    linarith
  have hpos_f : 0 < ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
    have : (j : ℝ) < (n : ℝ) := by nlinarith only [hj, ha2, hδ0, hn_pos]
    positivity
  have hmul_le : (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) * ((1 + δ / 2) * (((n - j).choose j : ℕ) : ℝ)) ≤
      (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) * (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) := by
    rw [hstep]
    have hnn : 0 ≤ (((n - j).choose j : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpoly hnn
    linarith
  have hle' : (1 + δ / 2) * (((n - j).choose j : ℕ) : ℝ) ≤ (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) :=
    le_of_mul_le_mul_left hmul_le hpos_f
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + δ / 2), mul_comm]
  exact hle'

private lemma right_ratio_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ, (alpha + δ / 2) * (n : ℝ) ≤ (j : ℝ) → 2 * (j + 1) ≤ n →
      (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) ≤ (1 - δ / 4) * (((n - j).choose j : ℕ) : ℝ) := by
  have ⟨ha1, ha2⟩ := alpha_bounds
  let N := Nat.ceil (100 / δ) + 20
  refine ⟨N, fun n hn j hj h2j => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
    linarith
  have hstep := choose_step_k h2j
  have hcast1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by rw [Nat.cast_sub (by omega)]
  have hcast2 : ((n - 2 * j : ℕ) : ℝ) = (n : ℝ) - 2 * (j : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast3 : ((n - 2 * j - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), hcast2]; norm_num
  have hcastj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2, hcast3, hcastj1] at hstep
  have hpoly : ((n : ℝ) - 2 * (j : ℝ)) * ((n : ℝ) - 2 * (j : ℝ) - 1) ≤
      (1 - δ / 4) * (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) := by
    let x : ℝ := (j : ℝ) / (n : ℝ)
    have hx_ge : alpha + δ / 2 ≤ x := (le_div_iff₀ hn_pos).mpr hj
    have hx_le : x ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
      linarith
    have hq : 5 * x ^ 2 - 5 * x + 1 ≤ -δ / 2 := by
      have hfac : 5 * x ^ 2 - 5 * x + 1 = -(5 * (x - alpha) * ((1 - alpha) - x)) := by
        linarith [alpha_sq]
      rw [hfac]
      have h1 : δ / 2 ≤ x - alpha := by linarith
      have h2 : (22 : ℝ) / 100 ≤ (1 - alpha) - x := by linarith
      have h3 : 5 * (δ / 2) * ((22 : ℝ) / 100) ≤ 5 * (x - alpha) * ((1 - alpha) - x) := by
        gcongr; linarith
      linarith
    have hx1 : x * (1 - x) ≤ 1 / 4 := by nlinarith only [sq_nonneg (x - 1 / 2)]
    have hmain : (1 - 2 * x) ^ 2 ≤ (1 - δ / 4) * (x * (1 - x)) := by
      have hdx : (δ / 4) * (x * (1 - x)) ≤ δ / 16 := by nlinarith only [hδ0, hx1]
      linarith [hq, hdx]
    have hj_eq : (j : ℝ) = x * (n : ℝ) := (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hj_eq]
    have h1 : ((n : ℝ) - 2 * (x * (n : ℝ))) * ((n : ℝ) - 2 * (x * (n : ℝ)) - 1) ≤
        (1 - 2 * x) ^ 2 * (n : ℝ) ^ 2 := by
      have hnn : 0 ≤ (n : ℝ) - 2 * (x * (n : ℝ)) := by nlinarith only [hx_le, hn_pos]
      nlinarith only [hnn]
    have h2 : (1 - δ / 4) * (x * (1 - x)) * (n : ℝ) ^ 2 ≤
        (1 - δ / 4) * ((x * (n : ℝ) + 1) * ((n : ℝ) - x * (n : ℝ))) := by
      have h1d : 0 ≤ 1 - δ / 4 := by linarith
      have hnx : 0 ≤ (n : ℝ) - x * (n : ℝ) := by nlinarith only [hx_le, hn_pos]
      have hprod : 0 ≤ (1 - δ / 4) * ((n : ℝ) - x * (n : ℝ)) := mul_nonneg h1d hnx
      nlinarith only [hprod]
    have h3 : (1 - 2 * x) ^ 2 * (n : ℝ) ^ 2 ≤ (1 - δ / 4) * (x * (1 - x)) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hmain (sq_nonneg _)
    linarith
  have hpos_f : 0 < ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
    have : (j : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) * ((j : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h2j
      linarith
    positivity
  have hmul_le : (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) * (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) ≤
      (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) * ((1 - δ / 4) * (((n - j).choose j : ℕ) : ℝ)) := by
    rw [hstep]
    have hnn : 0 ≤ (((n - j).choose j : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpoly hnn
    linarith
  exact le_of_mul_le_mul_left hmul_le hpos_f

private lemma tail_ratio_small {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - alpha * n| ≤ δ * n),
        (((n - k).choose k : ℕ) : ℝ) ^ L) /
      (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k : ℕ => |(k : ℝ) - alpha * n| ≤ δ * n),
        (((n - k).choose k : ℕ) : ℝ) ^ L)) atTop (𝓝 0) := by
  obtain ⟨N1, hN1⟩ := left_ratio_bound hδ0 hδ1
  obtain ⟨N2, hN2⟩ := right_ratio_bound hδ0 hδ1
  have ⟨ha1, ha2⟩ := alpha_bounds
  let r : ℝ := max (1 / (1 + δ / 2)) (1 - δ / 4)
  have hr_pos : 0 < r := by
    have : 0 < 1 - δ / 4 := by linarith
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hr_lt1 : r < 1 := by
    refine max_lt ?_ (by linarith)
    rw [div_lt_one (by linarith)]
    linarith
  -- Show for large n, each tail term <= r^(⌊δ n / 4⌋) * S_mid
  have hbound : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - alpha * n| ≤ δ * n),
        (((n - k).choose k : ℕ) : ℝ) ^ L) /
      (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k : ℕ => |(k : ℝ) - alpha * n| ≤ δ * n),
        (((n - k).choose k : ℕ) : ℝ) ^ L) ≤
      ((n : ℝ) + 1) * r ^ (Nat.floor (δ * (n : ℝ) / 4)) := by
    filter_upwards [eventually_ge_atTop (max (max N1 N2) (Nat.ceil (20 / δ) + 20))] with n hn
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : (Nat.ceil (20 / δ) : ℝ) + 20 ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have hdn : 20 ≤ δ * (n : ℝ) := by
      have h1 : 20 / δ ≤ (Nat.ceil (20 / δ) : ℝ) := Nat.le_ceil _
      have hdiv : 20 / δ ≤ (n : ℝ) := by linarith
      have := (div_le_iff₀ hδ0).mp hdiv
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    let M : Finset ℕ := (Finset.range (n / 2 + 1)).filter (fun k : ℕ => |(k : ℝ) - alpha * n| ≤ δ * n)
    let T : Finset ℕ := (Finset.range (n / 2 + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - alpha * n| ≤ δ * n)
    let k0 : ℕ := Nat.floor ((alpha - δ / 2) * (n : ℝ))
    let k1 : ℕ := Nat.ceil ((alpha + δ / 2) * (n : ℝ))
    have hk0_le : (k0 : ℝ) ≤ (alpha - δ / 2) * (n : ℝ) :=
      Nat.floor_le (by nlinarith)
    have hk0_gt : (alpha - δ / 2) * (n : ℝ) - 1 < (k0 : ℝ) := by
      have := Nat.lt_floor_add_one ((alpha - δ / 2) * (n : ℝ))
      linarith
    have hk1_ge : (alpha + δ / 2) * (n : ℝ) ≤ (k1 : ℝ) := Nat.le_ceil _
    have hk1_lt : (k1 : ℝ) < (alpha + δ / 2) * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by nlinarith)
    have hk0_mem : k0 ∈ M := by
      simp only [M, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have : (k0 : ℝ) < (n : ℝ) / 2 := by nlinarith
        have : 2 * k0 < n := by
          have : (2 * k0 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        omega
      · rw [abs_le]; constructor <;> nlinarith
    have hk1_mem : k1 ∈ M := by
      simp only [M, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have : (k1 : ℝ) < (n : ℝ) / 2 := by nlinarith
        have : 2 * k1 < n := by
          have : (2 * k1 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        omega
      · rw [abs_le]; constructor <;> nlinarith
    have hM_pos : 0 < ∑ k ∈ M, (((n - k).choose k : ℕ) : ℝ) ^ L := by
      have hterm : 0 < (((n - k0).choose k0 : ℕ) : ℝ) ^ L := by
        have hk0_2 : k0 ≤ n - k0 := by
          have : (k0 : ℝ) < (n : ℝ) / 2 := by nlinarith
          have : (2 * k0 : ℝ) < (n : ℝ) := by linarith
          have : 2 * k0 < n := by exact_mod_cast this
          omega
        have : 0 < (n - k0).choose k0 := Nat.choose_pos hk0_2
        positivity
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j => (((n - j).choose j : ℕ) : ℝ) ^ L)
        (fun _ _ => by positivity) hk0_mem)
    rw [div_le_iff₀ hM_pos]
    have hterm_le : ∀ k ∈ T,
        (((n - k).choose k : ℕ) : ℝ) ^ L ≤
          r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (∑ j ∈ M, (((n - j).choose j : ℕ) : ℝ) ^ L) := by
      intro k hk
      simp only [T, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk_lt, hk_out⟩ := hk
      have h2k : 2 * k ≤ n := by omega
      have hcase : (k : ℝ) < (alpha - δ) * (n : ℝ) ∨ (alpha + δ) * (n : ℝ) < (k : ℝ) := by
        rw [abs_le, not_and_or, not_le, not_le] at hk_out
        rcases hk_out with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases hcase with hleft | hright
      · have hle_k0 : k ≤ k0 := by
          have : (k : ℝ) < (k0 : ℝ) := by nlinarith
          exact_mod_cast le_of_lt this
        have h2k0 : 2 * k0 ≤ n := by
          have : (2 * k0 : ℝ) < (n : ℝ) := by nlinarith
          have : 2 * k0 < n := by exact_mod_cast this
          omega
        have hstep := step_down_left (le_of_lt hr_pos) hle_k0 h2k0 fun j _ hjk0 =>
          le_trans (hN1 n hn1 j (le_trans (by exact_mod_cast le_of_lt hjk0) hk0_le))
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hdiff : Nat.floor (δ * (n : ℝ) / 4) ≤ k0 - k := by
          have h1 : (Nat.floor (δ * (n : ℝ) / 4) : ℝ) ≤ δ * (n : ℝ) / 4 := Nat.floor_le (by positivity)
          have h2 : (Nat.floor (δ * (n : ℝ) / 4) : ℝ) + (k : ℝ) ≤ (k0 : ℝ) := by linarith
          have : Nat.floor (δ * (n : ℝ) / 4) + k ≤ k0 := by exact_mod_cast h2
          omega
        have hr_pow : r ^ (k0 - k) ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) :=
          pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt1) hdiff
        have hbase : (((n - k).choose k : ℕ) : ℝ) ≤
            r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (((n - k0).choose k0 : ℕ) : ℝ) :=
          le_trans hstep (mul_le_mul_of_nonneg_right hr_pow (by positivity))
        have hpowL : (((n - k).choose k : ℕ) : ℝ) ^ L ≤
            (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ L * (((n - k0).choose k0 : ℕ) : ℝ) ^ L := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hbase L
        have hpowL_le : (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ L ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) := by
          have hr1 : r ^ (Nat.floor (δ * (n : ℝ) / 4)) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt1)
          calc (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ L
              ≤ (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ 1 := pow_le_pow_of_le_one (by positivity) hr1 hL
            _ = r ^ (Nat.floor (δ * (n : ℝ) / 4)) := pow_one _
        calc (((n - k).choose k : ℕ) : ℝ) ^ L
            ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (((n - k0).choose k0 : ℕ) : ℝ) ^ L :=
              le_trans hpowL (mul_le_mul_of_nonneg_right hpowL_le (by positivity))
          _ ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (∑ j ∈ M, (((n - j).choose j : ℕ) : ℝ) ^ L) := by
              gcongr
              exact Finset.single_le_sum (f := fun j => (((n - j).choose j : ℕ) : ℝ) ^ L)
                (fun _ _ => by positivity) hk0_mem
      · have hge_k1 : k1 ≤ k := by
          have : (k1 : ℝ) < (k : ℝ) := by nlinarith
          exact_mod_cast le_of_lt this
        have hstep := step_down_right (le_of_lt hr_pos) hge_k1 h2k fun j hj1 hjk =>
          le_trans (hN2 n hn2 j (le_trans hk1_ge (by exact_mod_cast hj1)) (by omega))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        have hdiff : Nat.floor (δ * (n : ℝ) / 4) ≤ k - k1 := by
          have h1 : (Nat.floor (δ * (n : ℝ) / 4) : ℝ) ≤ δ * (n : ℝ) / 4 := Nat.floor_le (by positivity)
          have h2 : (Nat.floor (δ * (n : ℝ) / 4) : ℝ) + (k1 : ℝ) ≤ (k : ℝ) := by linarith
          have : Nat.floor (δ * (n : ℝ) / 4) + k1 ≤ k := by exact_mod_cast h2
          omega
        have hr_pow : r ^ (k - k1) ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) :=
          pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt1) hdiff
        have hbase : (((n - k).choose k : ℕ) : ℝ) ≤
            r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (((n - k1).choose k1 : ℕ) : ℝ) :=
          le_trans hstep (mul_le_mul_of_nonneg_right hr_pow (by positivity))
        have hpowL : (((n - k).choose k : ℕ) : ℝ) ^ L ≤
            (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ L * (((n - k1).choose k1 : ℕ) : ℝ) ^ L := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hbase L
        have hpowL_le : (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ L ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) := by
          have hr1 : r ^ (Nat.floor (δ * (n : ℝ) / 4)) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt1)
          calc (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ L
              ≤ (r ^ (Nat.floor (δ * (n : ℝ) / 4))) ^ 1 := pow_le_pow_of_le_one (by positivity) hr1 hL
            _ = r ^ (Nat.floor (δ * (n : ℝ) / 4)) := pow_one _
        calc (((n - k).choose k : ℕ) : ℝ) ^ L
            ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (((n - k1).choose k1 : ℕ) : ℝ) ^ L :=
              le_trans hpowL (mul_le_mul_of_nonneg_right hpowL_le (by positivity))
          _ ≤ r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (∑ j ∈ M, (((n - j).choose j : ℕ) : ℝ) ^ L) := by
              gcongr
              exact Finset.single_le_sum (f := fun j => (((n - j).choose j : ℕ) : ℝ) ^ L)
                (fun _ _ => by positivity) hk1_mem
    calc ∑ k ∈ T, (((n - k).choose k : ℕ) : ℝ) ^ L
        ≤ ∑ _k ∈ T, (r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (∑ j ∈ M, (((n - j).choose j : ℕ) : ℝ) ^ L)) :=
          Finset.sum_le_sum hterm_le
      _ = (T.card : ℝ) * (r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (∑ j ∈ M, (((n - j).choose j : ℕ) : ℝ) ^ L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * r ^ (Nat.floor (δ * (n : ℝ) / 4)) * (∑ j ∈ M, (((n - j).choose j : ℕ) : ℝ) ^ L) := by
          have hcard : T.card ≤ n + 1 := by
            calc T.card ≤ (Finset.range (n / 2 + 1)).card := Finset.card_filter_le _ _
              _ = n / 2 + 1 := Finset.card_range _
              _ ≤ n + 1 := by omega
          have hcardR : (T.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
          rw [mul_assoc]
          gcongr
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r ^ (Nat.floor (δ * (n : ℝ) / 4))) atTop (𝓝 0) := by
    -- r^m <= (1 / (m * (1/r - 1)))^2 etc.; even simpler: r^(δ n / 4 - 1) and r^x * x^2 -> 0
    have hinv : 1 < r⁻¹ := one_lt_inv_iff₀.mpr ⟨hr_pos, hr_lt1⟩
    let c : ℝ := r⁻¹ - 1
    have hc : 0 < c := by linarith
    -- (1 + c)^m >= m*(m-1)/2 * c^2 for m >= 2
    have hle_inv : ∀ m : ℕ, 2 ≤ m → r ^ m ≤ 2 / ((m : ℝ) * ((m : ℝ) - 1) * c ^ 2) := by
      intro m hm
      have hbin : (m : ℝ) * ((m : ℝ) - 1) / 2 * c ^ 2 ≤ (1 + c) ^ m := by
        have hchoose : (m.choose 2 : ℝ) * c ^ 2 ≤ (1 + c) ^ m := by
          have hsum := add_pow c 1 m
          rw [add_comm] at hsum
          have hmem : 2 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f := fun i => c ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
            (fun i _ => by positivity) hmem
          rw [← hsum] at hle
          simpa [one_pow, mul_one, mul_comm] using hle
        have hch2 : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
          rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          norm_num
        rwa [hch2] at hchoose
      have h1c : 1 + c = r⁻¹ := by simp [c]
      rw [h1c, inv_pow] at hbin
      have hpos_m : 0 < (m : ℝ) * ((m : ℝ) - 1) * c ^ 2 := by
        have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        positivity
      rw [le_div_iff₀ hpos_m]
      have hrp : 0 < r ^ m := pow_pos hr_pos m
      have h1 : ((m : ℝ) * ((m : ℝ) - 1) * c ^ 2) * r ^ m ≤ 2 := by
        have := mul_le_mul_of_nonneg_right hbin (le_of_lt hrp)
        rw [inv_mul_cancel₀ (ne_of_gt hrp)] at this
        linarith
      linarith
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (show Tendsto (fun n : ℕ => 256 / (δ ^ 2 * c ^ 2) / (n : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (Nat.ceil (20 / δ) + 20)] with n hn
    have hdn : 20 ≤ δ * (n : ℝ) := by
      have h1 : 20 / δ ≤ (Nat.ceil (20 / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (20 / δ) : ℝ) + 20 ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : 20 / δ ≤ (n : ℝ) := by linarith
      have := (div_le_iff₀ hδ0).mp h3
      linarith
    let m := Nat.floor (δ * (n : ℝ) / 4)
    have hm_ge : δ * (n : ℝ) / 4 - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (δ * (n : ℝ) / 4); linarith
    have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by linarith
    have hm2 : 2 ≤ m := by
      have : (2 : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hrm := hle_inv m hm2
    have hn_ge20 : (20 : ℝ) ≤ (n : ℝ) := by
      have : 20 ≤ n := le_trans (Nat.le_add_left 20 _) hn
      exact_mod_cast this
    have hm_lower : δ * (n : ℝ) / 8 ≤ (m : ℝ) - 1 := by linarith
    have hm_lower2 : δ * (n : ℝ) / 8 ≤ (m : ℝ) := by linarith
    have hden_ge : (δ * (n : ℝ) / 8) * (δ * (n : ℝ) / 8) * c ^ 2 ≤ (m : ℝ) * ((m : ℝ) - 1) * c ^ 2 := by
      gcongr
    have h1 : r ^ m ≤ 128 / (δ ^ 2 * c ^ 2 * (n : ℝ) ^ 2) := by
      calc r ^ m ≤ 2 / ((m : ℝ) * ((m : ℝ) - 1) * c ^ 2) := hrm
        _ ≤ 2 / ((δ * (n : ℝ) / 8) * (δ * (n : ℝ) / 8) * c ^ 2) := by
            gcongr
        _ = 128 / (δ ^ 2 * c ^ 2 * (n : ℝ) ^ 2) := by
            have hn_ne : (n : ℝ) ≠ 0 := by linarith
            have hdc_ne : δ ^ 2 * c ^ 2 ≠ 0 := by positivity
            field_simp [hn_ne, hdc_ne]; norm_num
    calc ((n : ℝ) + 1) * r ^ m
        ≤ (2 * (n : ℝ)) * (128 / (δ ^ 2 * c ^ 2 * (n : ℝ) ^ 2)) := by
          gcongr
          linarith
      _ = 256 / (δ ^ 2 * c ^ 2) / (n : ℝ) := by
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          have hdc_ne : δ ^ 2 * c ^ 2 ≠ 0 := by positivity
          field_simp [hn_ne, hdc_ne]; norm_num
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound hzero

lemma main_proof :
    ∀ L : ℕ, Tendsto (fun n : ℕ => (F (n + 1) L : ℝ) / (F n L : ℝ)) atTop
      (𝓝 (((Nat.fib L : ℝ) * Real.sqrt 5 + lucas L) / 2)) := by
  intro L
  rw [target_eq_goldenRatio_pow L]
  by_cases hL0 : L = 0
  · subst hL0; simpa using tendsto_L_zero
  have hL : 1 ≤ L := Nat.pos_of_ne_zero hL0
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick δ small enough that ((1-x)/(1-2x))^L is within ε/4 of φ^L for |x - α| <= 2δ
  have hcont : ContinuousAt (fun x : ℝ => ((1 - x) / (1 - 2 * x)) ^ L) alpha := by
    refine ContinuousAt.pow ?_ L
    refine ContinuousAt.div (continuousAt_const.sub continuousAt_id)
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
    have ⟨_, ha2⟩ := alpha_bounds
    linarith
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont (ε / 4) (by linarith)
  let δ : ℝ := min (min (δ0 / 3) (1 / 10)) (1 / 20)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 10 := le_trans (min_le_left _ _) (min_le_right _ _)
  have htail := tail_ratio_small hL hδ_pos hδ_le
  -- Also use tail_ratio_small with δ/2 for F(n+1, L) since M_{δ/2}(n+1) ⊆ M_δ(n) for large n!
  have htail2 := tail_ratio_small hL (show 0 < δ / 2 by linarith) (by linarith)
  -- Choose η > 0 small enough
  have hphi_pos : 0 < Real.goldenRatio ^ L := pow_pos Real.goldenRatio_pos L
  let η : ℝ := min (1 / 2) (ε / (4 * (Real.goldenRatio ^ L + ε + 1)))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htail η hη_pos)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp htail2 η hη_pos)
  let N := max (max N1 N2) (Nat.ceil (20 / δ) + 20)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n + 1 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    omega
  have hdn : 20 ≤ δ * (n : ℝ) := by
    have h1 : 20 / δ ≤ (Nat.ceil (20 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (20 / δ) : ℝ) + 20 ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have h3 : 20 / δ ≤ (n : ℝ) := by linarith
    have := (div_le_iff₀ hδ_pos).mp h3
    linarith
  let M : Finset ℕ := (Finset.range (n / 2 + 1)).filter (fun k : ℕ => |(k : ℝ) - alpha * n| ≤ δ * n)
  let T : Finset ℕ := (Finset.range (n / 2 + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - alpha * n| ≤ δ * n)
  let M' : Finset ℕ := (Finset.range ((n + 1) / 2 + 1)).filter (fun k : ℕ => |(k : ℝ) - alpha * (n + 1 : ℕ)| ≤ (δ / 2) * (n + 1 : ℕ))
  let T' : Finset ℕ := (Finset.range ((n + 1) / 2 + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - alpha * (n + 1 : ℕ)| ≤ (δ / 2) * (n + 1 : ℕ))
  -- Key inclusion: M' ⊆ M!
  have hM'_sub_M : M' ⊆ M := by
    intro k hk
    simp only [M', M, Finset.mem_filter, Finset.mem_range] at hk ⊢
    have ⟨ha1, ha2⟩ := alpha_bounds
    have habs : |(k : ℝ) - alpha * (n : ℝ)| ≤ δ * (n : ℝ) := by
      rw [abs_le] at hk ⊢
      push_cast at hk
      constructor <;> nlinarith
    refine ⟨?_, habs⟩
    have : (k : ℝ) < (n : ℝ) / 2 := by
      rw [abs_le] at habs; nlinarith
    have : (2 * k : ℝ) < (n : ℝ) := by linarith
    have : 2 * k < n := by exact_mod_cast this
    omega
  -- Define the four sums
  let Smid : ℝ := ∑ k ∈ M, (((n - k).choose k : ℕ) : ℝ) ^ L
  let Stail : ℝ := ∑ k ∈ T, (((n - k).choose k : ℕ) : ℝ) ^ L
  let Smid1 : ℝ := ∑ k ∈ M, (((n + 1 - k).choose k : ℕ) : ℝ) ^ L
  let S'mid : ℝ := ∑ k ∈ M', (((n + 1 - k).choose k : ℕ) : ℝ) ^ L
  let S'tail : ℝ := ∑ k ∈ T', (((n + 1 - k).choose k : ℕ) : ℝ) ^ L
  have hFn : (F n L : ℝ) = Smid + Stail := by
    unfold F; push_cast
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (n / 2 + 1)) _ _).symm
  have hFn1 : (F (n + 1) L : ℝ) = S'mid + S'tail := by
    unfold F; push_cast
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range ((n + 1) / 2 + 1)) _ _).symm
  have hSmid_pos : 0 < Smid := by
    let k0 := Nat.floor (alpha * (n : ℝ))
    have ⟨ha1, ha2⟩ := alpha_bounds
    have hk0_mem : k0 ∈ M := by
      simp only [M, Finset.mem_filter, Finset.mem_range]
      have hfl1 : (k0 : ℝ) ≤ alpha * (n : ℝ) := Nat.floor_le (by positivity)
      have hfl2 : alpha * (n : ℝ) - 1 < (k0 : ℝ) := by
        have := Nat.lt_floor_add_one (alpha * (n : ℝ)); linarith
      refine ⟨?_, ?_⟩
      · have : (2 * k0 : ℝ) < (n : ℝ) := by nlinarith
        have : 2 * k0 < n := by exact_mod_cast this
        omega
      · rw [abs_le]; constructor <;> linarith
    have hk0_pos : 0 < (((n - k0).choose k0 : ℕ) : ℝ) ^ L := by
      have hk0_le : k0 ≤ n - k0 := by
        have hfl1 : (k0 : ℝ) ≤ alpha * (n : ℝ) := Nat.floor_le (by positivity)
        have : (2 * k0 : ℝ) < (n : ℝ) := by nlinarith
        have : 2 * k0 < n := by exact_mod_cast this
        omega
      have : 0 < (n - k0).choose k0 := Nat.choose_pos hk0_le
      positivity
    exact lt_of_lt_of_le hk0_pos (Finset.single_le_sum (f := fun k => (((n - k).choose k : ℕ) : ℝ) ^ L)
      (fun _ _ => by positivity) hk0_mem)
  have hS'mid_le_Smid1 : S'mid ≤ Smid1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hM'_sub_M (fun _ _ _ => by positivity)
  have hSmid1_le_Fn1 : Smid1 ≤ (F (n + 1) L : ℝ) := by
    unfold F; push_cast
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro k hk
    simp only [M, Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  -- Pointwise ratio on M: (φ^L - ε/4) * c(n,k)^L <= c(n+1,k)^L <= (φ^L + ε/4) * c(n,k)^L
  have hterm_ratio : ∀ k ∈ M,
      (Real.goldenRatio ^ L - ε / 4) * (((n - k).choose k : ℕ) : ℝ) ^ L ≤
        (((n + 1 - k).choose k : ℕ) : ℝ) ^ L ∧
      (((n + 1 - k).choose k : ℕ) : ℝ) ^ L ≤
        (Real.goldenRatio ^ L + ε / 4) * (((n - k).choose k : ℕ) : ℝ) ^ L := by
    intro k hk
    simp only [M, Finset.mem_filter, Finset.mem_range] at hk
    have h2k : 2 * k ≤ n := by omega
    have hstep := choose_step_n h2k
    have hden_pos : (0 : ℝ) < ((n + 1 - 2 * k : ℕ) : ℝ) := by
      have : 0 < n + 1 - 2 * k := by omega
      positivity
    have hrat_eq : (((n + 1 - k).choose k : ℕ) : ℝ) =
        (((n + 1 - k : ℕ) : ℝ) / ((n + 1 - 2 * k : ℕ) : ℝ)) * (((n - k).choose k : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hden_pos), mul_comm]
      exact hstep
    rw [hrat_eq, mul_pow]
    let x : ℝ := (k : ℝ) / ((n : ℝ) + 1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfrac : (((n + 1 - k : ℕ) : ℝ) / ((n + 1 - 2 * k : ℕ) : ℝ)) = (1 - x) / (1 - 2 * x) := by
      have h1 : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2 : ((n + 1 - 2 * k : ℕ) : ℝ) = (n : ℝ) + 1 - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1, h2]
      dsimp only [x]
      have hne1 : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
      have hne2 : (n : ℝ) + 1 - 2 * (k : ℝ) ≠ 0 := by linarith
      field_simp [hne1, hne2]
    rw [hfrac]
    have hx_dist : dist x alpha < δ0 := by
      rw [Real.dist_eq]
      have ⟨ha1, ha2⟩ := alpha_bounds
      have hk_abs : |(k : ℝ) - alpha * (n : ℝ)| ≤ δ * (n : ℝ) := hk.2
      rw [abs_le] at hk_abs
      have h1 : x - alpha = ((k : ℝ) - alpha * (n : ℝ) - alpha) / ((n : ℝ) + 1) := by
        dsimp only [x]; field_simp [ne_of_gt hn1_pos]; ring
      rw [h1, abs_div, abs_of_pos hn1_pos, div_lt_iff₀ hn1_pos]
      have hδ_lt : 2 * δ < δ0 := by
        have : δ ≤ δ0 / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      rw [abs_lt]
      constructor <;> nlinarith only [hk_abs, ha1, ha2, hδ_lt, hdn, hδ_pos]
    have hnear := hδ0 hx_dist
    rw [alpha_ratio, Real.dist_eq, abs_lt] at hnear
    constructor <;> gcongr <;> linarith
  have hSmid1_lo : (Real.goldenRatio ^ L - ε / 4) * Smid ≤ Smid1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => (hterm_ratio k hk).1
  have hSmid1_hi : Smid1 ≤ (Real.goldenRatio ^ L + ε / 4) * Smid := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => (hterm_ratio k hk).2
  have hStail_le : Stail ≤ η * Smid := by
    have h1 := hN1 n hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    change Stail / Smid < η at h1
    exact (div_le_iff₀ hSmid_pos).mp (le_of_lt h1)
  have hS'mid_pos : 0 < S'mid := by
    let k0 := Nat.floor (alpha * ((n + 1 : ℕ) : ℝ))
    have ⟨ha1, ha2⟩ := alpha_bounds
    have hk0_mem : k0 ∈ M' := by
      simp only [M', Finset.mem_filter, Finset.mem_range]
      have hfl1 : (k0 : ℝ) ≤ alpha * ((n + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have hfl2 : alpha * ((n + 1 : ℕ) : ℝ) - 1 < (k0 : ℝ) := by
        have := Nat.lt_floor_add_one (alpha * ((n + 1 : ℕ) : ℝ)); linarith
      refine ⟨?_, ?_⟩
      · have : (2 * k0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast at hfl1 ⊢; nlinarith only [hfl1, ha2, hdn, hδ_pos]
        have : 2 * k0 < n + 1 := by exact_mod_cast this
        omega
      · rw [abs_le]; push_cast at hfl1 hfl2 ⊢; constructor <;> nlinarith only [hfl1, hfl2, hdn, hδ_pos]
    have hk0_pos : 0 < (((n + 1 - k0).choose k0 : ℕ) : ℝ) ^ L := by
      have hk0_le : k0 ≤ n + 1 - k0 := by
        have hfl1 : (k0 : ℝ) ≤ alpha * ((n + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
        have : (2 * k0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast at hfl1 ⊢; nlinarith only [hfl1, ha2, hdn, hδ_pos]
        have : 2 * k0 < n + 1 := by exact_mod_cast this
        omega
      have : 0 < (n + 1 - k0).choose k0 := Nat.choose_pos hk0_le
      positivity
    exact lt_of_lt_of_le hk0_pos (Finset.single_le_sum (f := fun k => (((n + 1 - k).choose k : ℕ) : ℝ) ^ L)
      (fun _ _ => by positivity) hk0_mem)
  have hS'tail_le : S'tail ≤ η * S'mid := by
    have h1 := hN2 (n + 1) hn2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    change S'tail / S'mid < η at h1
    exact (div_le_iff₀ hS'mid_pos).mp (le_of_lt h1)
  have hFn_pos : 0 < (F n L : ℝ) := by
    rw [hFn]; have : 0 ≤ Stail := Finset.sum_nonneg (fun _ _ => by positivity); linarith
  have hFn_le : (F n L : ℝ) ≤ (1 + η) * Smid := by linarith
  have hFn_ge : Smid ≤ (F n L : ℝ) := by
    have : 0 ≤ Stail := Finset.sum_nonneg (fun _ _ => by positivity); linarith
  have hFn1_le : (F (n + 1) L : ℝ) ≤ (1 + η) * Smid1 := by
    nlinarith only [hFn1, hS'tail_le, hS'mid_le_Smid1, hη_pos]
  -- Now conclude |(F(n+1,L)/F(n,L)) - φ^L| < ε!
  rw [Real.dist_eq, abs_lt]
  have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
  have hη_le2 : η * (Real.goldenRatio ^ L + ε + 1) ≤ ε / 4 := by
    have : η ≤ ε / (4 * (Real.goldenRatio ^ L + ε + 1)) := min_le_right _ _
    have hpos : 0 < 4 * (Real.goldenRatio ^ L + ε + 1) := by positivity
    have := (le_div_iff₀ hpos).mp this
    linarith
  constructor
  · -- Lower bound: φ^L - ε < F(n+1)/F(n)
    suffices hlo : Real.goldenRatio ^ L - ε < (F (n + 1) L : ℝ) / (F n L : ℝ) by linarith
    rw [lt_div_iff₀ hFn_pos]
    by_cases hneg : Real.goldenRatio ^ L - ε ≤ 0
    · have hFn1_pos : 0 < (F (n + 1) L : ℝ) := by linarith
      nlinarith only [hneg, hFn_pos, hFn1_pos]
    · push_neg at hneg
      have h1 : (Real.goldenRatio ^ L - ε) * (1 + η) < Real.goldenRatio ^ L - ε / 4 := by
        nlinarith only [hη_pos, hη_le1, hη_le2, hε, hphi_pos]
      calc (Real.goldenRatio ^ L - ε) * (F n L : ℝ)
          ≤ (Real.goldenRatio ^ L - ε) * ((1 + η) * Smid) :=
            mul_le_mul_of_nonneg_left hFn_le (le_of_lt hneg)
        _ = ((Real.goldenRatio ^ L - ε) * (1 + η)) * Smid := by ring
        _ < (Real.goldenRatio ^ L - ε / 4) * Smid := mul_lt_mul_of_pos_right h1 hSmid_pos
        _ ≤ Smid1 := hSmid1_lo
        _ ≤ (F (n + 1) L : ℝ) := hSmid1_le_Fn1
  · -- Upper bound: F(n+1)/F(n) < φ^L + ε
    suffices hhi : (F (n + 1) L : ℝ) / (F n L : ℝ) < Real.goldenRatio ^ L + ε by linarith
    rw [div_lt_iff₀ hFn_pos]
    have h1 : (1 + η) * (Real.goldenRatio ^ L + ε / 4) < Real.goldenRatio ^ L + ε := by
      nlinarith only [hη_pos, hη_le1, hη_le2, hε, hphi_pos]
    calc (F (n + 1) L : ℝ)
        ≤ (1 + η) * Smid1 := hFn1_le
      _ ≤ (1 + η) * ((Real.goldenRatio ^ L + ε / 4) * Smid) :=
          mul_le_mul_of_nonneg_left hSmid1_hi (by linarith)
      _ = ((1 + η) * (Real.goldenRatio ^ L + ε / 4)) * Smid := by ring
      _ < (Real.goldenRatio ^ L + ε) * Smid := mul_lt_mul_of_pos_right h1 hSmid_pos
      _ ≤ (Real.goldenRatio ^ L + ε) * (F n L : ℝ) :=
          mul_le_mul_of_nonneg_left hFn_ge (by linarith)

end OMA.S_oeis_a181547

theorem OMA.solution : type_of% @OMA.S_oeis_a181547.main :=
  OMA.S_oeis_a181547.main_proof
