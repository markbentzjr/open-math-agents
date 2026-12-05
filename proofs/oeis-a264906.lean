import OMAStatements.S_oeis_a264906

open scoped Topology
open Filter

namespace OMA.P_oeis_a264906

open OMA.S_oeis_a264906

/-!
## Disproof of the OEIS A264906 Conjectures

For `n = 132`, the odd power series representing the geometric loop length
`L(132) = (2 * 128 / gcd(132, 4)) * t * cos(t / 132) = 64 * t * cos(t / 132)` has
2nd coefficient `c 1 = -32 / 132^2 = -2 / 1089`, whose reduced numerator is `-2`.
However, `-A000265(132 - 4) = -A000265(128) = -1 ≠ -2`.
(Note: the 3rd-term conjecture also fails at `n = 22`, where `c 2 = 3 / 937024` has
numerator `3 ≠ 1 = A109375(18)`.)
-/

private lemma a000265_128 : a000265 128 = 1 := by
  unfold a000265
  have h : padicValNat 2 128 = 7 := by
    have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
    rw [h128, padicValNat.prime_pow]
  rw [h]
  norm_num

private lemma tendsto_cos_sub_one_div_sq :
    Tendsto (fun u : ℝ => (Real.cos u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ))) := by
  have hsin : Tendsto (fun v : ℝ => Real.sin v / v) (𝓝[≠] 0) (𝓝 1) := by
    have hd := Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hEq : (fun v : ℝ => Real.sin v / v) = slope Real.sin 0 := by
      funext v
      simp [slope, Real.sin_zero, div_eq_inv_mul]
    rw [hEq]
    simpa [Real.cos_zero] using hd
  have hhalf : Tendsto (fun u : ℝ => u / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun u : ℝ => u / 2) (𝓝 (0 : ℝ)) (𝓝 (0 / 2)) :=
        tendsto_id.div_const 2
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_ne_zero hu two_ne_zero
  have hcomp : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * (Real.sin (u / 2) / (u / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) * 1 ^ 2)) :=
    ((hsin.comp hhalf).pow 2).const_mul (-(1 / 2 : ℝ))
  have hEq : (fun u : ℝ => -(1 / 2 : ℝ) * (Real.sin (u / 2) / (u / 2)) ^ 2) =ᶠ[𝓝[≠] 0]
      fun u : ℝ => (Real.cos u - 1) / u ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at this
      have hsq : Real.cos (u / 2) ^ 2 = 1 - Real.sin (u / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (u / 2)]
      linarith
    rw [hcos]
    field_simp [hu]
    ring
  simpa using hcomp.congr' hEq

private lemma tail_tendsto_zero {a : ℕ → ℝ} (ha : Summable fun k => |a k|) :
    Tendsto (fun t : ℝ => t ^ 2 * ∑' k : ℕ, a k * t ^ (2 * k)) (𝓝[≠] 0) (𝓝 0) := by
  have hbdd : ∀ t : ℝ, |t| ≤ 1 → |∑' k : ℕ, a k * t ^ (2 * k)| ≤ ∑' k : ℕ, |a k| := by
    intro t ht
    have hle : ∀ k : ℕ, ‖a k * t ^ (2 * k)‖ ≤ |a k| := fun k => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      have hpow : |t| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      exact mul_le_of_le_one_right (abs_nonneg _) hpow
    have hsumm : Summable fun k : ℕ => a k * t ^ (2 * k) :=
      ha.of_norm_bounded hle
    calc
      |∑' k : ℕ, a k * t ^ (2 * k)| = ‖∑' k : ℕ, a k * t ^ (2 * k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖a k * t ^ (2 * k)‖ := norm_tsum_le_tsum_norm hsumm.norm
      _ ≤ ∑' k : ℕ, |a k| := hsumm.norm.tsum_le_tsum hle ha
  set M : ℝ := ∑' k : ℕ, |a k|
  have hM : 0 ≤ M := tsum_nonneg fun k => abs_nonneg (a k)
  have hlo : Tendsto (fun t : ℝ => -(M * t ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -(M * t ^ 2)) (𝓝 (0 : ℝ)) (𝓝 (-(M * 0 ^ 2))) :=
      ((tendsto_id.pow 2).const_mul M).neg
    simpa using this.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun t : ℝ => M * t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => M * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (M * 0 ^ 2)) :=
      (tendsto_id.pow 2).const_mul M
    simpa using this.mono_left nhdsWithin_le_nhds
  have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hIoo] with t ht
    have h1 : |∑' k : ℕ, a k * t ^ (2 * k)| ≤ M :=
      hbdd t (le_of_lt (abs_lt.mpr ht))
    have h2 : -M ≤ ∑' k : ℕ, a k * t ^ (2 * k) := neg_le_of_abs_le h1
    nlinarith [sq_nonneg t]
  · filter_upwards [hIoo] with t ht
    have h1 : |∑' k : ℕ, a k * t ^ (2 * k)| ≤ M :=
      hbdd t (le_of_lt (abs_lt.mpr ht))
    have h2 : ∑' k : ℕ, a k * t ^ (2 * k) ≤ M := le_of_abs_le h1
    nlinarith [sq_nonneg t]

private lemma coeff_one_132 {c : ℕ → ℚ}
    (ht : ∀ t : ℝ, HasSum (fun k => (c k : ℝ) * t ^ (2 * k + 1))
      ((2 * ((132 - 4 : ℕ) : ℝ) / (Nat.gcd 132 4 : ℝ)) * t * Real.cos (t / (132 : ℝ)))) :
    c 1 = -2 / 1089 := by
  have hcoeff64 : (2 * ((132 - 4 : ℕ) : ℝ) / (Nat.gcd 132 4 : ℝ)) = 64 := by
    have hg : Nat.gcd 132 4 = 4 := by decide
    rw [hg]
    norm_num
  have ht' : ∀ t : ℝ, HasSum (fun k => (c k : ℝ) * t ^ (2 * k + 1))
      (64 * t * Real.cos (t / 132)) := fun t => by
    simpa only [hcoeff64] using ht t
  have hsum_abs : Summable fun k : ℕ => |(c k : ℝ)| := by
    have ht2 : Tendsto (fun k : ℕ => (c k : ℝ) * (2 : ℝ) ^ (2 * k + 1)) atTop (𝓝 0) :=
      (ht' 2).summable.tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, |(c k : ℝ)| ≤ (1 / 4 : ℝ) ^ k := by
      filter_upwards [ht2.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1))] at hk
      have h2pow : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [h2pow] at hk
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have h1 : |(c k : ℝ)| * (4 : ℝ) ^ k ≤ 1 := by linarith [abs_nonneg (c k : ℝ)]
      calc
        |(c k : ℝ)| = |(c k : ℝ)| * (4 : ℝ) ^ k / (4 : ℝ) ^ k := by
            field_simp [h4pos.ne']
        _ ≤ 1 / (4 : ℝ) ^ k := div_le_div_of_nonneg_right h1 h4pos.le
        _ = (1 / 4 : ℝ) ^ k := by rw [one_div_pow]
    have hgeom : Summable fun k : ℕ => (1 / 4 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact Summable.of_norm_bounded_eventually_nat hgeom
      (by filter_upwards [hev] with k hk; simpa [Real.norm_eq_abs, abs_abs] using hk)
  have hsum_shift1 : Summable fun k : ℕ => |(c (k + 1) : ℝ)| :=
    (summable_nat_add_iff 1).mpr hsum_abs
  have hsum_shift2 : Summable fun k : ℕ => |(c (k + 2) : ℝ)| :=
    (summable_nat_add_iff 2).mpr hsum_abs
  -- Step 1: Identify `c 0 = 64`
  have hc0_eq : (c 0 : ℝ) = 64 := by
    have hEq : (fun t : ℝ => (c 0 : ℝ) + t ^ 2 * ∑' k : ℕ, (c (k + 1) : ℝ) * t ^ (2 * k)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ => 64 * Real.cos (t / 132) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      have ht_ne : t ≠ 0 := ht0
      have htsum := (ht' t).tsum_eq
      rw [(ht' t).summable.tsum_eq_zero_add] at htsum
      have hshift : (∑' k : ℕ, (c (k + 1) : ℝ) * t ^ (2 * (k + 1) + 1)) =
          t ^ 3 * ∑' k : ℕ, (c (k + 1) : ℝ) * t ^ (2 * k) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => by ring
      rw [hshift] at htsum
      have hpow1 : t ^ (2 * 0 + 1) = t := by ring
      rw [hpow1] at htsum
      have hdiv : ((c 0 : ℝ) * t + t ^ 3 * ∑' k : ℕ, (c (k + 1) : ℝ) * t ^ (2 * k)) / t =
          (64 * t * Real.cos (t / 132)) / t := congrArg (· / t) htsum
      have hL : ((c 0 : ℝ) * t + t ^ 3 * ∑' k : ℕ, (c (k + 1) : ℝ) * t ^ (2 * k)) / t =
          (c 0 : ℝ) + t ^ 2 * ∑' k : ℕ, (c (k + 1) : ℝ) * t ^ (2 * k) := by
        field_simp [ht_ne]
      have hR : (64 * t * Real.cos (t / 132)) / t = 64 * Real.cos (t / 132) := by
        field_simp [ht_ne]
      rw [hL, hR] at hdiv
      exact hdiv
    have hLHS : Tendsto (fun t : ℝ => (c 0 : ℝ) + t ^ 2 * ∑' k : ℕ, (c (k + 1) : ℝ) * t ^ (2 * k))
        (𝓝[≠] 0) (𝓝 ((c 0 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tail_tendsto_zero hsum_shift1)
    have hRHS : Tendsto (fun t : ℝ => 64 * Real.cos (t / 132)) (𝓝[≠] 0) (𝓝 64) := by
      have h1 : Tendsto (fun t : ℝ => 64 * Real.cos (t / 132)) (𝓝 (0 : ℝ)) (𝓝 (64 * Real.cos (0 / 132))) :=
        (Real.continuous_cos.continuousAt.tendsto.comp (tendsto_id.div_const 132)).const_mul 64
      simpa [Real.cos_zero] using h1.mono_left nhdsWithin_le_nhds
    have hres := tendsto_nhds_unique hLHS (hRHS.congr' hEq.symm)
    linarith
  -- Step 2: Identify `c 1 = -2 / 1089`
  have hc1_real : (c 1 : ℝ) = -(2 : ℝ) / 1089 := by
    have hEq : (fun t : ℝ => (c 1 : ℝ) + t ^ 2 * ∑' k : ℕ, (c (k + 2) : ℝ) * t ^ (2 * k)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ => (64 / 132 ^ 2) * ((Real.cos (t / 132) - 1) / (t / 132) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      have ht_ne : t ≠ 0 := ht0
      have hsplit := (ht' t).summable.sum_add_tsum_nat_add 2
      rw [(ht' t).tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
      have hshift : (∑' k : ℕ, (c (k + 2) : ℝ) * t ^ (2 * (k + 2) + 1)) =
          t ^ 5 * ∑' k : ℕ, (c (k + 2) : ℝ) * t ^ (2 * k) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => by ring
      rw [hshift, hc0_eq] at hsplit
      have hsub : (c 1 : ℝ) * t ^ 3 + t ^ 5 * ∑' k : ℕ, (c (k + 2) : ℝ) * t ^ (2 * k) =
          64 * t * (Real.cos (t / 132) - 1) := by
        have h1 : (64 : ℝ) * t ^ (2 * 0 + 1) = 64 * t := by ring
        have h2 : (c 1 : ℝ) * t ^ (2 * 1 + 1) = (c 1 : ℝ) * t ^ 3 := by ring
        rw [h1, h2] at hsplit
        linarith
      have hdiv := congrArg (· / t ^ 3) hsub
      have hL : ((c 1 : ℝ) * t ^ 3 + t ^ 5 * ∑' k : ℕ, (c (k + 2) : ℝ) * t ^ (2 * k)) / t ^ 3 =
          (c 1 : ℝ) + t ^ 2 * ∑' k : ℕ, (c (k + 2) : ℝ) * t ^ (2 * k) := by
        field_simp [ht_ne]
      have hR : (64 * t * (Real.cos (t / 132) - 1)) / t ^ 3 =
          (64 / 132 ^ 2) * ((Real.cos (t / 132) - 1) / (t / 132) ^ 2) := by
        field_simp [ht_ne]
      rw [hL, hR] at hdiv
      exact hdiv
    have hLHS : Tendsto (fun t : ℝ => (c 1 : ℝ) + t ^ 2 * ∑' k : ℕ, (c (k + 2) : ℝ) * t ^ (2 * k))
        (𝓝[≠] 0) (𝓝 ((c 1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tail_tendsto_zero hsum_shift2)
    have hdiv132 : Tendsto (fun t : ℝ => t / 132) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ => t / 132) (𝓝 (0 : ℝ)) (𝓝 (0 / 132)) :=
          tendsto_id.div_const 132
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht0
        exact div_ne_zero ht0 (by norm_num)
    have hRHS : Tendsto (fun t : ℝ => (64 / 132 ^ 2 : ℝ) *
        ((Real.cos (t / 132) - 1) / (t / 132) ^ 2))
        (𝓝[≠] 0) (𝓝 ((64 / 132 ^ 2 : ℝ) * (-(1 / 2 : ℝ)))) :=
      (tendsto_cos_sub_one_div_sq.comp hdiv132).const_mul (64 / 132 ^ 2 : ℝ)
    have hres := tendsto_nhds_unique hLHS (hRHS.congr' hEq.symm)
    linarith
  exact Rat.cast_injective (α := ℝ) (by simpa using hc1_real)

end OMA.P_oeis_a264906

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264906.main) := by
  intro hmain
  obtain ⟨c, _, ht, _, hc1, _⟩ := hmain 132 (by norm_num)
  have hval : c 1 = -2 / 1089 := OMA.P_oeis_a264906.coeff_one_132 ht
  rw [hval, OMA.P_oeis_a264906.a000265_128] at hc1
  norm_num at hc1
