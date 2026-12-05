import FormalConjectures.ErdosProblems.«929»

open Filter Erdos929 Nat in
theorem OMA.solution : type_of% @Erdos929.erdos_929.variants.trivial_upper := fun k => by
  classical
  apply S_le
  set d := (k + 1)!
  set P := AllHaveSmallPrimeFactor (k + 1) k
  have hd : 0 < d := factorial_pos _
  have hP (n) : P (d + n) = P n := propext <| forall₂_congr fun i _ => exists_congr fun p =>
    and_congr_right fun hp => and_congr_right fun h => by
      rw [add_assoc, Nat.dvd_add_right (dvd_factorial hp.pos h)]
  have hc (q r) : count P (d * q + r) = q * count P d + count P r := by
    induction q with
    | zero => simp
    | succ q ih => rw [show d * (q + 1) + r = d + (d * q + r) by ring, count_add]; simp [hP, ih]; ring
  refine ⟨count P d / d, div_pos (cast_pos.2 <| pos_of_ne_zero <| count_ne_iff_exists.2 ⟨1 % d,
    mod_lt _ hd, fun i hi => by
      have := Finset.mem_Icc.1 hi
      rw [mod_eq_of_lt (one_lt_factorial.2 (by omega))]
      exact ⟨_, minFac_prime (by omega), (minFac_le (by omega)).trans (by omega), minFac_dvd _⟩⟩)
    (by positivity), ?_⟩
  have hn (b) : ({n | P n} ∩ Set.Iio b).ncard = count P b := by
    rw [show {n | P n} ∩ Set.Iio b = ↑((Finset.range b).filter P) by ext; simp [and_comm],
      Set.ncard_coe_finset, count_eq_card_filter_range]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, hn, Set.ncard_Iio_nat]
  refine tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm' ?_
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  filter_upwards [eventually_gt_atTop 0] with b hb
  have h1 := hc (b / d) (b % d)
  rw [div_add_mod] at h1
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  have := mul_pos (cast_pos.2 hd) hb
  have h2 : (count P (b % d) : ℝ) ≤ d := by exact_mod_cast (count_le _).trans (mod_lt b hd).le
  have h3 : ((b % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (mod_lt b hd).le
  have h4 : (count P d : ℝ) ≤ d := by exact_mod_cast count_le _
  have e : (count P b : ℝ) / b - count P d / d =
      (count P (b % d) * d - (b % d : ℕ) * count P d) / (d * b) := by
    rw [h1]; push_cast; field_simp; rw [show (b : ℝ) = d * (b / d : ℕ) + (b % d : ℕ) by exact_mod_cast (div_add_mod b d).symm]
    ring
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos this,
    show (d : ℝ) / b = d * d / (d * b) by field_simp]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) this.le <;> nlinarith
