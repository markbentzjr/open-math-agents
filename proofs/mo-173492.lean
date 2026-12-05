import OMAStatements.S_mo_173492
import Mathlib

open OMA.S_mo_173492 Set Filter Topology

namespace OMA.P173492

theorem Li2_zero : Li2 0 = 0 := by simp [Li2]

theorem Li2_one : Li2 1 = Real.pi ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2
    (by simpa using hasSum_zeta_two)
  have := h.tsum_eq
  simp only [Nat.cast_add, Nat.cast_one] at this
  unfold Li2
  simp only [one_pow]
  rw [← this]

theorem summ (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) : Summable (fun n : ℕ => r ^ n) :=
  summable_geometric_of_lt_one hr0 hr

theorem Li2_cont : ContinuousOn Li2 (Icc 0 1) := by
  unfold Li2
  refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ?_ ?_ ?_
  · intro n
    fun_prop
  · have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa [add_comm] using this
  · intro n x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_one₀ hx0 hx1

theorem Li2_deriv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Li2 (-Real.log (1 - x) / x) x := by
  obtain ⟨hx0, hx1⟩ := hx
  set r : ℝ := (1 + x) / 2 with hr
  have hxr : x < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr0 : 0 < r := by rw [hr]; linarith
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (0 : ℝ) r →
      HasDerivAt (fun z : ℝ => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (y ^ n / ((n : ℝ) + 1)) y := by
    intro n y _
    have h1 := (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)
    refine h1.congr_deriv ?_
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp
    field_simp
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (0 : ℝ) r → ‖y ^ n / ((n : ℝ) + 1)‖ ≤ r ^ n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hy.1; positivity)]
    calc y ^ n / ((n : ℝ) + 1) ≤ y ^ n / 1 := by
          apply div_le_div_of_nonneg_left (by have := hy.1; positivity) one_pos
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      _ = y ^ n := by simp
      _ ≤ r ^ n := pow_le_pow_left₀ hy.1.le hy.2.le n
  have hs0 : Summable fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summ r hr0.le hr1)
    calc x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤ x ^ (n + 1) / 1 := by
          apply div_le_div_of_nonneg_left (by positivity) one_pos
          have : (1 : ℝ) ≤ ((n : ℝ) + 1) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          nlinarith
      _ = x ^ (n + 1) := by simp
      _ ≤ r ^ n := by
          calc x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
            _ ≤ r ^ n := pow_le_pow_left₀ hx0.le hxr.le n
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (z : ℝ) => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => y ^ n / ((n : ℝ) + 1)) (u := fun n : ℕ => r ^ n) (t := Ioo (0 : ℝ) r)
    (y₀ := x) (y := x) (summ r hr0.le hr1) isOpen_Ioo isPreconnected_Ioo hg hg'
    ⟨hx0, hxr⟩ hs0 ⟨hx0, hxr⟩
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_pos hx0]; exact hx1)
  have e : ∑' n : ℕ, x ^ n / ((n : ℝ) + 1) = -Real.log (1 - x) / x := by
    have h2 : HasSum (fun n : ℕ => x ^ n / ((n : ℝ) + 1)) (-Real.log (1 - x) / x) := by
      have := hsum.div_const x
      have e2 : (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) / x) = fun n : ℕ => x ^ n / ((n : ℝ) + 1) := by
        funext n
        field_simp
        ring
      rw [e2] at this
      exact this
    exact h2.tsum_eq
  rw [e] at key
  exact key

noncomputable def phi (x : ℝ) : ℝ := Li2 x + Li2 (1 - x) + Real.log x * Real.log (1 - x)

theorem phi_deriv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt phi 0 x := by
  obtain ⟨hx0, hx1⟩ := hx
  have h1 := Li2_deriv x ⟨hx0, hx1⟩
  have hm : (1 - x) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 := (Li2_deriv (1 - x) hm).comp x ((hasDerivAt_id x).const_sub 1)
  have h3 := (Real.hasDerivAt_log hx0.ne').mul (((hasDerivAt_id x).const_sub 1).log (by simp; linarith))
  have h := (h1.add h2).add h3
  refine h.congr_deriv ?_
  have : (1 - x) ≠ 0 := by linarith
  have hx0' : x ≠ 0 := hx0.ne'
  simp only [sub_sub_cancel, id]
  field_simp
  ring

theorem phi_const (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : phi x = phi (1 / 2) := by
  have hdiff : DifferentiableOn ℝ phi (Ioo 0 1) :=
    fun y hy => (phi_deriv y hy).differentiableAt.differentiableWithinAt
  have hder : (Ioo (0 : ℝ) 1).EqOn (deriv phi) 0 := fun y hy => (phi_deriv y hy).deriv
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hder hx
    ⟨by norm_num, by norm_num⟩

theorem logprod_tendsto :
    Tendsto (fun x : ℝ => Real.log x * Real.log (1 - x)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  have hg : Tendsto (fun x : ℝ => |x * Real.log x| / (1 - x)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun x : ℝ => |x * Real.log x|) 0 := Real.continuous_mul_log.abs.continuousAt
    have h2 : ContinuousAt (fun x : ℝ => 1 - x) 0 := (continuous_const.sub continuous_id).continuousAt
    have a : Tendsto (fun x : ℝ => |x * Real.log x|) (𝓝 0) (𝓝 0) := by simpa using h1.tendsto
    have b : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 1) := by simpa using h2.tendsto
    have h := a.div b one_ne_zero
    rw [zero_div] at h
    exact h
  refine squeeze_zero_norm' ?_ (hg.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨hx0, hx1⟩ := hx
  have h1x : 0 < 1 - x := by linarith
  have hlog1 : -Real.log (1 - x) ≤ x / (1 - x) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
    rw [Real.log_inv] at this
    have e : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
    linarith
  have hlog0 : 0 ≤ -Real.log (1 - x) := by
    have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith)
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith : Real.log (1 - x) ≤ 0)]
  calc |Real.log x| * -Real.log (1 - x) ≤ |Real.log x| * (x / (1 - x)) :=
        mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _)
    _ = |x * Real.log x| / (1 - x) := by
        rw [abs_mul, abs_of_pos hx0]; field_simp

theorem phi_tendsto : Tendsto phi (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  have hA : Tendsto Li2 (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have := ((Li2_cont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).tendsto
    rwa [Li2_zero] at this
  have hmap : Tendsto (fun x : ℝ => 1 - x) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[Icc (0 : ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 1) := by
        have h := (show Continuous fun x : ℝ => (1 : ℝ) - x by fun_prop).tendsto 0
        simpa using h
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hB : Tendsto (fun x : ℝ => Li2 (1 - x)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    have := (Li2_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hmap
    rwa [Li2_one] at this
  have h := (hA.add hB).add logprod_tendsto
  rw [add_zero, zero_add] at h
  exact h

theorem Li2_half : Li2 (1 / 2) = Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [closure_Ioo (by norm_num)]
    exact ⟨le_rfl, zero_le_one⟩
  have hc : Tendsto phi (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (phi (1 / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (phi_const x hx).symm
  have h := tendsto_nhds_unique hc phi_tendsto
  have e : phi (1 / 2) = 2 * Li2 (1 / 2) + Real.log 2 ^ 2 := by
    unfold phi
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [e] at h
  linarith

end OMA.P173492

open OMA.P173492 in
theorem OMA.solution : type_of% @OMA.S_mo_173492.main := by
  exact Li2_half
