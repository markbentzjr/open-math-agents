import OMAStatements.S_mse_2003625
import Mathlib
open Filter Asymptotics

namespace Construction
noncomputable def threshold (j : ℕ) : ℕ := 2 ^ (2 ^ j)
noncomputable def step (j : ℕ) (x : ℝ) : ℝ :=
  if (threshold j : ℝ) ≤ x then ((j + 1 : ℕ) * threshold j : ℕ) else 0
noncomputable def perturbation (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌊x⌋₊ + 1), step j x
noncomputable def g (x : ℝ) : ℝ := x + perturbation x

lemma step_nonneg (j : ℕ) (x : ℝ) : 0 ≤ step j x := by
  unfold step
  split <;> positivity

lemma step_monotone (j : ℕ) : Monotone (step j) := by
  intro x y hxy
  unfold step
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (le_trans hx hxy)).elim
  · positivity
  · exact le_rfl

lemma perturbation_monotone : Monotone perturbation := by
  intro x y hxy
  unfold perturbation
  calc
    _ ≤ ∑ j ∈ Finset.range (⌊x⌋₊ + 1), step j y :=
      Finset.sum_le_sum (fun j _ => step_monotone j hxy)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
      (fun j _ _ => step_nonneg j y)

lemma g_strictMono : StrictMono g := by
  intro x y hxy
  dsimp [g]
  linarith [perturbation_monotone hxy.le]

lemma threshold_gt (j : ℕ) : j < threshold j := by
  exact lt_trans (show j < 2 ^ j from Nat.lt_two_pow_self) (show 2 ^ j < 2 ^ (2 ^ j) from Nat.lt_two_pow_self)

lemma spike_lower (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (threshold j : ℝ) ≤ perturbation (threshold j : ℝ) := by
  have hj : j ∈ Finset.range (⌊(threshold j : ℝ)⌋₊ + 1) := by
    simp only [Nat.floor_natCast, Finset.mem_range]
    have := threshold_gt j
    omega
  have h := Finset.single_le_sum (s := Finset.range (⌊(threshold j : ℝ)⌋₊ + 1))
    (fun k _ => step_nonneg k (threshold j : ℝ)) hj
  simpa [perturbation, step, Nat.cast_mul] using h

lemma not_bigO : ¬ g =O[atTop] (fun x : ℝ => x) := by
  intro hg
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hg
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨j, hj⟩ := exists_nat_gt (max b C)
  have hjb : b < (j : ℝ) := lt_of_le_of_lt (le_max_left _ _) hj
  have hjC : C < (j : ℝ) := lt_of_le_of_lt (le_max_right _ _) hj
  have hx0 : (0 : ℝ) < threshold j := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j) (threshold_gt j))
  have hjx : (j : ℝ) < threshold j := by exact_mod_cast threshold_gt j
  have hbound := hb (threshold j : ℝ) (le_of_lt (lt_trans hjb hjx))
  have hspike := spike_lower j
  have hpos : 0 ≤ g (threshold j : ℝ) := by
    dsimp [g]
    have hp : 0 ≤ ((j + 1 : ℕ) : ℝ) * (threshold j : ℝ) := mul_nonneg (Nat.cast_nonneg _) hx0.le
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hpos, Real.norm_eq_abs, abs_of_pos hx0] at hbound
  have hc : 0 < ((j : ℝ) - C) * (threshold j : ℝ) := mul_pos (sub_pos.mpr hjC) hx0
  dsimp [g] at hbound
  push_cast at hspike
  nlinarith

lemma idx_succ (x : ℝ) (hx : 0 ≤ x) :
    OMA.S_mse_2003625.idx (fun n => n + 1) x = Finset.range ⌊x⌋₊ := by
  ext n
  simp only [OMA.S_mse_2003625.idx, Finset.mem_filter, Finset.mem_range]
  have hcast : ((n + 1 : ℕ) : ℝ) ≤ x ↔ n + 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).symm
  rw [hcast]
  omega

lemma harmonic_sum (x : ℝ) :
    (∑ n ∈ Finset.range ⌊x⌋₊, (1 : ℝ) / (n + 1 : ℕ)) = (harmonic ⌊x⌋₊ : ℝ) := by
  simp [harmonic, one_div]

lemma harmonic_lower (x : ℝ) (hx : 0 ≤ x) :
    Real.log x ≤ ∑ n ∈ Finset.range ⌊x⌋₊, (1 : ℝ) / (n + 1 : ℕ) := by
  rw [harmonic_sum]
  exact log_le_harmonic_floor x hx

lemma one_step_sum_bound (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    (∑ n ∈ Finset.range ⌊x⌋₊, step j (x / (n + 1 : ℕ))) ≤ x * (j + 1) := by
  let t : ℝ := threshold j
  have ht : 0 < t := by
    dsimp [t]
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j) (threshold_gt j))
  let F := (Finset.range ⌊x⌋₊).filter (fun n => t ≤ x / (n + 1 : ℕ))
  have hsub : F ⊆ Finset.range ⌊x / t⌋₊ := by
    intro n hn
    have hn' : t ≤ x / (n + 1 : ℕ) := (Finset.mem_filter.mp hn).2
    have hden : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hmul : t * (n + 1 : ℕ) ≤ x := (le_div_iff₀ hden).mp hn'
    have hdiv : ((n + 1 : ℕ) : ℝ) ≤ x / t := (le_div_iff₀ ht).2 (by nlinarith)
    have hnle : n + 1 ≤ ⌊x / t⌋₊ := Nat.le_floor hdiv
    simp only [Finset.mem_range]
    omega
  have hcard : F.card ≤ ⌊x / t⌋₊ := by
    simpa using Finset.card_le_card hsub
  have hfloor : (⌊x / t⌋₊ : ℝ) ≤ x / t := Nat.floor_le (div_nonneg hx ht.le)
  have hcount : (F.card : ℝ) * t ≤ x := by
    have hcast : (F.card : ℝ) ≤ ⌊x / t⌋₊ := by exact_mod_cast hcard
    have := mul_le_mul_of_nonneg_right (hcast.trans hfloor) ht.le
    rwa [div_mul_cancel₀ _ (ne_of_gt ht)] at this
  have hs : (∑ n ∈ Finset.range ⌊x⌋₊, step j (x / (n + 1 : ℕ))) =
      (F.card : ℝ) * ((j + 1 : ℕ) : ℝ) * t := by
    simp [step, F, t, Finset.sum_ite, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [hs]
  have hj : (0 : ℝ) ≤ (j + 1 : ℕ) := by positivity
  calc
    _ = ((F.card : ℝ) * t) * ((j + 1 : ℕ) : ℝ) := by ring
    _ ≤ x * ((j + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hcount hj
    _ = _ := by push_cast; ring

noncomputable def weights (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌊x⌋₊ + 1), if (threshold j : ℝ) ≤ x then (j + 1 : ℕ) else 0

lemma error_sum_bound (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ Finset.range ⌊x⌋₊, perturbation (x / (n + 1 : ℕ))) ≤ x * weights x := by
  have hdiv (n : ℕ) : x / (n + 1 : ℕ) ≤ x := by
    apply div_le_self hx
    exact_mod_cast (Nat.le_add_left 1 n)
  calc
    _ ≤ ∑ n ∈ Finset.range ⌊x⌋₊, ∑ j ∈ Finset.range (⌊x⌋₊ + 1), step j (x / (n + 1 : ℕ)) := by
      apply Finset.sum_le_sum
      intro n hn
      unfold perturbation
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.range_mono
        exact Nat.add_le_add_right (Nat.floor_mono (hdiv n)) 1
      · intro j hj hnot
        exact step_nonneg _ _
    _ = ∑ j ∈ Finset.range (⌊x⌋₊ + 1), ∑ n ∈ Finset.range ⌊x⌋₊, step j (x / (n + 1 : ℕ)) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (⌊x⌋₊ + 1), if (threshold j : ℝ) ≤ x then x * (j + 1 : ℕ) else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs with h
      · simpa using one_step_sum_bound x hx j
      · apply le_of_eq
        apply Finset.sum_eq_zero
        intro n hn
        simp only [step]
        rw [if_neg]
        exact fun h' => h (le_trans h' (hdiv n))
    _ = x * weights x := by
      simp [weights, Finset.mul_sum, mul_ite]

noncomputable def level (x : ℝ) : ℕ := Nat.log 2 (Nat.log 2 ⌊x⌋₊)

lemma active_le_level (x : ℝ) (hx : 0 ≤ x) (j : ℕ) (hj : (threshold j : ℝ) ≤ x) :
    j ≤ level x := by
  have h1 : threshold j ≤ ⌊x⌋₊ := Nat.le_floor hj
  have h2 : 2 ^ j ≤ Nat.log 2 ⌊x⌋₊ := Nat.le_log_of_pow_le (by omega) h1
  exact Nat.le_log_of_pow_le (by omega) h2

lemma weights_bound (x : ℝ) (hx : 0 ≤ x) :
    weights x ≤ (((level x + 1 : ℕ) : ℝ) ^ 2) := by
  unfold weights
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ j ∈ Finset.range (level x + 1), ((j + 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        apply Finset.mem_range.mpr
        have h := (Finset.mem_filter.mp hj).2
        have := active_le_level x hx j h
        omega
      · intro j hj hnot
        positivity
    _ ≤ ∑ _j ∈ Finset.range (level x + 1), ((level x + 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_range.mp hj
      exact_mod_cast (show j + 1 ≤ level x + 1 by omega)
    _ = _ := by simp [pow_two]; ring

lemma level_threshold (x : ℝ) (hx : 2 ≤ x) : (threshold (level x) : ℝ) ≤ x := by
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hpos : 0 < Nat.log 2 ⌊x⌋₊ := Nat.log_pos (by omega) hfloor
  have h1 : 2 ^ level x ≤ Nat.log 2 ⌊x⌋₊ :=
    Nat.pow_le_of_le_log (by omega) (le_refl _)
  have h2 : threshold (level x) ≤ ⌊x⌋₊ := Nat.pow_le_of_le_log (by omega) h1
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))

lemma weights_nonneg (x : ℝ) : 0 ≤ weights x := by
  unfold weights
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> positivity

lemma weights_littleO_log : weights =o[atTop] Real.log := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < ε * Real.log 2 / 4 := by positivity
  have hsmall : (fun j : ℕ => (j : ℝ) ^ 2) =o[atTop] (fun j : ℕ => (2 : ℝ) ^ j) :=
    isLittleO_pow_const_const_pow_of_one_lt 2 (by norm_num)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp hsmall) hδ)
  let K' := max K 1
  filter_upwards [Filter.eventually_ge_atTop ((threshold K' : ℝ) + 2)] with x hx
  have hx2 : 2 ≤ x := by
    have ht : (0 : ℝ) ≤ threshold K' := by positivity
    linarith
  have hthr : (threshold K' : ℝ) ≤ x := by linarith
  have hlevel : K' ≤ level x := active_le_level x (by linarith) K' hthr
  have hlevelK : K ≤ level x := le_trans (le_max_left _ _) hlevel
  have hlevel1 : 1 ≤ level x := le_trans (le_max_right _ _) hlevel
  have hp := hK (level x) hlevelK
  have hp' : ((level x : ℝ) ^ 2) ≤ (ε * Real.log 2 / 4) * (2 : ℝ) ^ level x := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (level x : ℝ) ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ level x)] using hp
  have hlog : (2 : ℝ) ^ level x * Real.log 2 ≤ Real.log x := by
    have htpos : (0 : ℝ) < threshold (level x) := by
      dsimp [threshold]
      positivity
    have h := Real.log_le_log htpos (level_threshold x hx2)
    simpa [threshold, Nat.cast_pow, Real.log_pow, mul_comm] using h
  have hshift : (((level x + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (level x : ℝ) ^ 2 := by
    have hj : (1 : ℝ) ≤ level x := by exact_mod_cast hlevel1
    push_cast
    nlinarith [sq_nonneg ((level x : ℝ) - 1)]
  have hmul := mul_le_mul_of_nonneg_left hlog hε.le
  have hw := weights_bound x (by linarith)
  have hnonneg := weights_nonneg x
  have hlognonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_nonneg hlognonneg]
  nlinarith

noncomputable def H (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌊x⌋₊, (1 : ℝ) / (n + 1 : ℕ)

noncomputable def error (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌊x⌋₊, perturbation (x / (n + 1 : ℕ))

lemma perturbation_nonneg (x : ℝ) : 0 ≤ perturbation x := by
  unfold perturbation
  exact Finset.sum_nonneg fun j _ => step_nonneg j x

lemma error_nonneg (x : ℝ) : 0 ≤ error x := by
  unfold error
  exact Finset.sum_nonneg fun n _ => perturbation_nonneg _

lemma error_littleO : error =o[atTop] (fun x => x * H x) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    (Asymptotics.isLittleO_iff.mp weights_littleO_log) hε] with x hx hw
  have hx0 : 0 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (weights_nonneg x), Real.norm_eq_abs,
    abs_of_nonneg hlog0] at hw
  have hH : Real.log x ≤ H x := harmonic_lower x hx0
  have hH0 : 0 ≤ H x := hlog0.trans hH
  have he : error x ≤ x * weights x := error_sum_bound x hx0
  rw [Real.norm_eq_abs, abs_of_nonneg (error_nonneg x), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hx0 hH0)]
  have h1 := mul_le_mul_of_nonneg_left hw hx0
  have h2 := mul_le_mul_of_nonneg_left hH (mul_nonneg hx0 hε.le)
  nlinarith

lemma sum_equivalent :
    ((fun x : ℝ => ∑ n ∈ OMA.S_mse_2003625.idx (fun n => n + 1) x, g (x / ((n + 1 : ℕ) : ℝ))) ~[atTop]
      (fun x : ℝ => x * ∑ n ∈ OMA.S_mse_2003625.idx (fun n => n + 1) x, 1 / ((n + 1 : ℕ) : ℝ))) := by
  have he : (fun x : ℝ => x * H x + error x) ~[atTop] (fun x => x * H x) :=
    (Asymptotics.IsEquivalent.refl).add_isLittleO error_littleO
  apply (he.congr_left ?_).congr_right ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [idx_succ x hx]
    simp [g, H, error, Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [idx_succ x hx]
    rfl
end Construction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2003625.main) := by
  intro h
  have hbad := h (fun n => n + 1) (by intro a b hab; exact Nat.add_lt_add_right hab 1) (by omega) Construction.g Construction.g_strictMono Construction.sum_equivalent
  exact Construction.not_bigO hbad