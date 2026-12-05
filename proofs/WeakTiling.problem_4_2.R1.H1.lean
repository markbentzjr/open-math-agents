import OMAReductions.R_WeakTiling_problem_4_2_R1

/-!
Proof of `OMA.R_WeakTiling_problem_4_2_R1.H1`: every real weak tiling of a finite union
of separated open intervals induces an anchored finite-rank endpoint balance model via
the atomic part of `Measure.dirac 0 + ν` and the signed semigroup support theorem.
-/

namespace NeonProof

open MeasureTheory Set ENNReal Filter Topology

section LatticeRep

/-- Any finite tuple of real numbers lies in the integer span of a finite ℚ-linearly
independent family of real numbers. -/
private theorem exists_int_basis :
    ∀ (m : ℕ) (f : Fin m → ℝ),
      ∃ (d : ℕ) (r : Fin d → ℝ) (c : Fin m → Fin d → ℤ),
        (∀ q : Fin d → ℚ, (∑ k, (q k : ℝ) * r k = 0) → ∀ k, q k = 0) ∧
        (∀ j, ∑ k, (c j k : ℝ) * r k = f j)
  | 0, _ =>
    ⟨0, Fin.elim0, Fin.elim0, fun _ _ k ↦ k.elim0, fun j ↦ j.elim0⟩
  | m + 1, f => by
    obtain ⟨d, r, c, hind, hrep⟩ := exists_int_basis m (fun j ↦ f j.castSucc)
    by_cases hspan : ∃ q : Fin d → ℚ, ∑ k, (q k : ℝ) * r k = f (Fin.last m)
    · obtain ⟨q, hq⟩ := hspan
      let Q : ℕ := ∏ k : Fin d, (q k).den
      have hQpos : 0 < Q := Finset.prod_pos fun k _ ↦ (q k).pos
      have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQpos.ne'
      have hQneQ : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQpos.ne'
      let r' : Fin d → ℝ := fun k ↦ r k / (Q : ℝ)
      let cLast : Fin d → ℤ := fun k ↦ (q k).num * ((Q / (q k).den : ℕ) : ℤ)
      let c' : Fin (m + 1) → Fin d → ℤ :=
        Fin.snoc (fun j k ↦ (Q : ℤ) * c j k) cLast
      refine ⟨d, r', c', ?_, ?_⟩
      · intro s hs k
        have hs' : ∑ i, ((s i / (Q : ℚ) : ℚ) : ℝ) * r i = 0 := by
          rw [← hs]
          apply Finset.sum_congr rfl
          intro i _
          simp only [r', Rat.cast_div, Rat.cast_natCast]
          ring
        have h0 := hind (fun i ↦ s i / (Q : ℚ)) hs' k
        exact (div_eq_zero_iff.mp h0).resolve_right hQneQ
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · rw [← hq]
          simp only [c', Fin.snoc_last]
          apply Finset.sum_congr rfl
          intro k _
          have hdvd : (q k).den ∣ Q :=
            Finset.dvd_prod_of_mem (fun i ↦ (q i).den) (Finset.mem_univ k)
          have hmul : ((Q / (q k).den : ℕ) : ℝ) * ((q k).den : ℝ) = (Q : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hdenne : ((q k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q k).pos.ne'
          simp only [cLast, r', Int.cast_mul, Int.cast_natCast, Rat.cast_def]
          field_simp [hQne, hdenne]
          rw [← hmul]
          ring
        · intro i
          simp only [c', Fin.snoc_castSucc, r', Int.cast_mul, Int.cast_natCast]
          rw [← hrep i]
          apply Finset.sum_congr rfl
          intro k _
          field_simp [hQne]
    · let r' : Fin (d + 1) → ℝ := Fin.snoc r (f (Fin.last m))
      let c' : Fin (m + 1) → Fin (d + 1) → ℤ :=
        Fin.snoc (fun j ↦ Fin.snoc (c j) 0) (Fin.snoc (fun _ ↦ 0) 1)
      refine ⟨d + 1, r', c', ?_, ?_⟩
      · intro s hs
        rw [Fin.sum_univ_castSucc] at hs
        simp only [r', Fin.snoc_castSucc, Fin.snoc_last] at hs
        have hlast : s (Fin.last d) = 0 := by
          by_contra hne
          have hneR : (s (Fin.last d) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
          apply hspan
          refine ⟨fun k ↦ -(s k.castSucc) / s (Fin.last d), ?_⟩
          have hsum : ∑ k : Fin d, ((-(s k.castSucc) / s (Fin.last d) : ℚ) : ℝ) * r k =
              -(∑ k : Fin d, (s k.castSucc : ℝ) * r k) / (s (Fin.last d) : ℝ) := by
            rw [← Finset.sum_neg_distrib, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro k _
            simp only [Rat.cast_div, Rat.cast_neg]
            ring
          rw [hsum, div_eq_iff hneR]
          linarith
        have hzero : ∑ k : Fin d, (s k.castSucc : ℝ) * r k = 0 := by
          simpa [hlast] using hs
        intro k
        refine Fin.lastCases hlast (fun i ↦ hind (fun i ↦ s i.castSucc) hzero i) k
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [c', r', Fin.sum_univ_castSucc]
        · intro i
          simp only [c', r', Fin.snoc_castSucc, Fin.sum_univ_castSucc, Fin.snoc_last,
            Int.cast_zero, zero_mul, add_zero]
          exact hrep i

end LatticeRep

section WeakTilingModel

private theorem endpoint_order {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j) (hn : 0 < n) :
    (∀ i : Fin n, a ⟨0, hn⟩ ≤ a i) ∧ (∀ i : Fin n, b i ≤ b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  constructor
  · intro i
    by_cases h : (⟨0, hn⟩ : Fin n) = i
    · rw [h]
    · have hlt : (⟨0, hn⟩ : Fin n) < i := lt_of_le_of_ne (Nat.zero_le i.val) h
      exact le_of_lt ((ha ⟨0, hn⟩).trans (hb ⟨0, hn⟩ i hlt))
  · intro i
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    by_cases h : i = ilast
    · rw [h]
    · have hlt : i < ilast := lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) h
      exact le_of_lt ((hb i ilast hlt).trans (ha ilast))

private theorem weak_tiling_measure_ae {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j)
    (ν : Measure ℝ) (hν : WeakTiling.IsWeakTilingMeasure (⋃ i, Ioo (a i) (b i)) ν) :
    let Ω := ⋃ i, Ioo (a i) (b i)
    let μ := Measure.dirac (0 : ℝ) + ν
    let S (x : ℝ) := {t : ℝ | x - t ∈ Ω}
    IsLocallyFiniteMeasure μ ∧
    (∀ x, μ (S x) < ⊤) ∧
    (∀ᵐ x ∂volume, μ (S x) = 1 ∧ (x ∈ Ω → ν (S x) = 0)) := by
  intro Ω μ S
  have hν_lf : IsLocallyFiniteMeasure ν := hν.2.2.1
  have : IsLocallyFiniteMeasure ν := hν_lf
  have : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨s, hs, hlt⟩ := hν_lf.1 x
    refine ⟨s, hs, ?_⟩
    dsimp [μ]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, hlt⟩
  obtain ⟨hmin, hmax⟩ := endpoint_order ha hb hn
  let i₀ : Fin n := ⟨0, hn⟩
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hS_sub (x : ℝ) : S x ⊆ Icc (x - b ilast) (x - a i₀) := by
    intro t ht
    rcases Set.mem_iUnion.mp ht with ⟨i, hi₁, hi₂⟩
    exact ⟨by linarith [hmax i], by linarith [hmin i]⟩
  have hμS_lt (x : ℝ) : μ (S x) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hS_sub x)) isCompact_Icc.measure_lt_top
  have hνS_lt (x : ℝ) : ν (S x) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hS_sub x)) isCompact_Icc.measure_lt_top
  refine ⟨inferInstance, hμS_lt, ?_⟩
  have hΩ_meas : MeasurableSet Ω := hν.2.1
  filter_upwards [hν.2.2.2] with x hx
  have hSm : MeasurableSet (S x) :=
    hΩ_meas.preimage (measurable_const.sub measurable_id)
  have hI : (∫ t, Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t) ∂ν) = (ν (S x)).toReal := by
    have hfun : (fun t ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t)) =
        (S x).indicator (fun _ ↦ (1 : ℝ)) := by
      funext t
      by_cases ht : x - t ∈ Ω <;> simp [Set.indicator, S, ht]
    rw [hfun, integral_indicator_const (1 : ℝ) hSm, smul_eq_mul, mul_one, Measure.real_def]
  rw [hI] at hx
  have hνne : ν (S x) ≠ ⊤ := (hνS_lt x).ne
  by_cases hxΩ : x ∈ Ω
  · have hc : x ∉ Ωᶜ := fun h ↦ h hxΩ
    rw [Set.indicator_of_notMem hc] at hx
    have hν0 : ν (S x) = 0 := by
      have := congrArg ENNReal.ofReal hx
      rw [ENNReal.ofReal_toReal hνne, ENNReal.ofReal_zero] at this
      exact this
    have h0S : (0 : ℝ) ∈ S x := by simpa [S] using hxΩ
    have hμ1 : μ (S x) = 1 := by
      simp [μ, Measure.add_apply, Measure.dirac_apply_of_mem h0S, hν0]
    exact ⟨hμ1, fun _ ↦ hν0⟩
  · have hc : x ∈ Ωᶜ := hxΩ
    rw [Set.indicator_of_mem hc] at hx
    have hν1 : ν (S x) = 1 := by
      have := congrArg ENNReal.ofReal hx
      rw [ENNReal.ofReal_toReal hνne, ENNReal.ofReal_one] at this
      exact this
    have h0S : (0 : ℝ) ∉ S x := by simpa [S] using hxΩ
    have hμ1 : μ (S x) = 1 := by
      simp [μ, Measure.add_apply, Measure.dirac_apply' _ hSm, Set.indicator_of_notMem h0S, hν1]
    exact ⟨hμ1, fun h ↦ (hxΩ h).elim⟩

private theorem nu_singleton_eq_zero_of_diff {n : ℕ} (a b : Fin n → ℝ)
    (ν : Measure ℝ)
    (hvan : ∀ᵐ y ∂volume, y ∈ (⋃ i, Ioo (a i) (b i)) →
      ν {t : ℝ | y - t ∈ ⋃ i, Ioo (a i) (b i)} = 0)
    {x t : ℝ} (hx : x ∈ ⋃ i, Ioo (a i) (b i)) (hxt : x - t ∈ ⋃ i, Ioo (a i) (b i)) :
    ν {t} = 0 := by
  let Ω := ⋃ i, Ioo (a i) (b i)
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun _ ↦ isOpen_Ioo
  let U := Ω ∩ (fun y ↦ y - t) ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.inter (hΩ_open.preimage (continuous_id.sub continuous_const))
  have hU_ne : U.Nonempty := ⟨x, hx, hxt⟩
  have hU_pos : volume U ≠ 0 := hU_open.measure_ne_zero volume hU_ne
  have hex : ∃ y ∈ U, y ∈ Ω → ν {s : ℝ | y - s ∈ Ω} = 0 := by
    by_contra hall
    push Not at hall
    have hsub : U ⊆ {y : ℝ | ¬ (y ∈ Ω → ν {s : ℝ | y - s ∈ Ω} = 0)} := fun y hy ↦ by
      obtain ⟨hyΩ, hne⟩ := hall y hy
      exact fun h ↦ hne (h hyΩ)
    have h0 : volume {y : ℝ | ¬ (y ∈ Ω → ν {s : ℝ | y - s ∈ Ω} = 0)} = 0 :=
      ae_iff.mp hvan
    exact hU_pos (le_antisymm ((measure_mono hsub).trans (le_of_eq h0)) zero_le)
  obtain ⟨y, ⟨hyΩ, hytΩ⟩, hy0⟩ := hex
  have hsub : ({t} : Set ℝ) ⊆ {s : ℝ | y - s ∈ Ω} := by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    exact hytΩ
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq (hy0 hyΩ))) zero_le

private theorem atomic_balance {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (hμ_ae : ∀ᵐ x ∂volume, μ {t : ℝ | x - t ∈ ⋃ i, Ioo (a i) (b i)} = 1) :
    ∀ p : ℝ, ∑ i, μ {p - a i} = ∑ i, μ {p - b i} := by
  let Ω := ⋃ i, Ioo (a i) (b i)
  let S (x : ℝ) := {t : ℝ | x - t ∈ Ω}
  have hS_eq (x : ℝ) : S x = ⋃ i : Fin n, Ioo (x - b i) (x - a i) := by
    ext t
    simp only [S, Ω, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioo]
    exact exists_congr fun i ↦ by constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hS_sum (x : ℝ) : μ (S x) = ∑ i : Fin n, μ (Ioo (x - b i) (x - a i)) := by
    rw [hS_eq x, measure_iUnion, tsum_fintype]
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne hij with h | h
      · have := hb i j h; linarith [hti.1, htj.2]
      · have := hb j i h; linarith [htj.1, hti.2]
    · intro i; exact measurableSet_Ioo
  let δ : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ b i - a i)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ sub_pos.mpr (ha i)
  have hδ_le (i : Fin n) : δ ≤ b i - a i := Finset.inf'_le _ (Finset.mem_univ i)
  have hdiff {y₁ y₂ : ℝ} (h₁ : μ (S y₁) = 1) (h₂ : μ (S y₂) = 1)
      (h12 : y₁ < y₂) (hsmall : y₂ - y₁ < δ) :
      ∑ i : Fin n, μ (Ioc (y₁ - b i) (y₂ - b i)) =
        ∑ i : Fin n, μ (Ico (y₁ - a i) (y₂ - a i)) := by
    have hlocal (i : Fin n) :
        μ (Ioo (y₂ - b i) (y₂ - a i)) + μ (Ioc (y₁ - b i) (y₂ - b i)) =
          μ (Ioo (y₁ - b i) (y₁ - a i)) + μ (Ico (y₁ - a i) (y₂ - a i)) := by
      have hlen : y₂ - y₁ < b i - a i := lt_of_lt_of_le hsmall (hδ_le i)
      have hdisj₁ : Disjoint (Ioo (y₂ - b i) (y₂ - a i)) (Ioc (y₁ - b i) (y₂ - b i)) := by
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        linarith [ht₁.1, ht₂.2]
      have hdisj₂ : Disjoint (Ioo (y₁ - b i) (y₁ - a i)) (Ico (y₁ - a i) (y₂ - a i)) := by
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        linarith [ht₁.2, ht₂.1]
      have hunion₁ : Ioo (y₂ - b i) (y₂ - a i) ∪ Ioc (y₁ - b i) (y₂ - b i) =
          Ioo (y₁ - b i) (y₂ - a i) := by
        ext t
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        · intro ⟨h1, h2⟩
          by_cases h : y₂ - b i < t
          · exact Or.inl ⟨h, h2⟩
          · exact Or.inr ⟨h1, le_of_not_gt h⟩
      have hunion₂ : Ioo (y₁ - b i) (y₁ - a i) ∪ Ico (y₁ - a i) (y₂ - a i) =
          Ioo (y₁ - b i) (y₂ - a i) := by
        ext t
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        · intro ⟨h1, h2⟩
          by_cases h : t < y₁ - a i
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨le_of_not_gt h, h2⟩
      rw [← measure_union hdisj₁ measurableSet_Ioc, hunion₁,
          ← measure_union hdisj₂ measurableSet_Ico, hunion₂]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hlocal i)
    simp only [Finset.sum_add_distrib, ← hS_sum, h₁, h₂] at hsum
    exact (ENNReal.add_right_inj one_ne_top).mp hsum
  have hex_good (u v : ℝ) (huv : u < v) : ∃ y ∈ Ioo u v, μ (S y) = 1 := by
    have hpos : volume (Ioo u v) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero volume ⟨(u + v) / 2, by constructor <;> linarith⟩
    by_contra hall
    push Not at hall
    have hsub : Ioo u v ⊆ {y : ℝ | μ (S y) ≠ 1} := fun y hy ↦ hall y hy
    have h0 : volume {y : ℝ | μ (S y) ≠ 1} = 0 := ae_iff.mp hμ_ae
    exact hpos (le_antisymm ((measure_mono hsub).trans (le_of_eq h0)) zero_le)
  intro p
  have hex₁ (k : ℕ) : ∃ y ∈ Ioo (p - δ / 2 ^ (k + 2)) (p - δ / 2 ^ (k + 3)), μ (S y) = 1 := by
    apply hex_good
    have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    have hstep : δ / 2 ^ (k + 3) < δ / 2 ^ (k + 2) := by
      rw [pow_succ]
      have : δ / (2 ^ (k + 2) * 2) = (δ / 2 ^ (k + 2)) / 2 := by ring
      rw [this]
      exact half_lt_self (div_pos hδ_pos h2)
    linarith
  have hex₂ (k : ℕ) : ∃ y ∈ Ioo (p + δ / 2 ^ (k + 3)) (p + δ / 2 ^ (k + 2)), μ (S y) = 1 := by
    apply hex_good
    have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    have hstep : δ / 2 ^ (k + 3) < δ / 2 ^ (k + 2) := by
      rw [pow_succ]
      have : δ / (2 ^ (k + 2) * 2) = (δ / 2 ^ (k + 2)) / 2 := by ring
      rw [this]
      exact half_lt_self (div_pos hδ_pos h2)
    linarith
  choose y₁ hy₁_mem hy₁_eq using hex₁
  choose y₂ hy₂_mem hy₂_eq using hex₂
  have hy₁_mono : Monotone y₁ := monotone_nat_of_le_succ fun k ↦
    le_of_lt ((hy₁_mem k).2.trans (hy₁_mem (k + 1)).1)
  have hy₂_anti : Antitone y₂ := antitone_nat_of_succ_le fun k ↦
    le_of_lt ((hy₂_mem (k + 1)).2.trans (hy₂_mem k).1)
  have hpow_zero : Tendsto (fun k : ℕ ↦ δ / 2 ^ (k + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := h1.const_mul (δ / 4)
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ ?_
    rw [pow_add, inv_pow]
    field_simp
    ring
  have hB_inter (i : Fin n) : (⋂ k : ℕ, Ioc (y₁ k - b i) (y₂ k - b i)) = {p - b i} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro ht
      have habs : ∀ k : ℕ, |t - (p - b i)| ≤ δ / 2 ^ (k + 2) := fun k ↦ by
        have h1 := (hy₁_mem k).1
        have h2 := (hy₂_mem k).2
        have htk := ht k
        rw [abs_le]
        constructor <;> linarith
      have hle0 : |t - (p - b i)| ≤ 0 :=
        ge_of_tendsto hpow_zero (Filter.Eventually.of_forall habs)
      have h0 : t - (p - b i) = 0 := abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
      linarith
    · rintro rfl k
      have h1 : (0 : ℝ) < δ / 2 ^ (k + 3) := by positivity
      exact ⟨by linarith [(hy₁_mem k).2], by linarith [(hy₂_mem k).1]⟩
  have hD_inter (i : Fin n) : (⋂ k : ℕ, Ico (y₁ k - a i) (y₂ k - a i)) = {p - a i} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ico, Set.mem_singleton_iff]
    constructor
    · intro ht
      have habs : ∀ k : ℕ, |t - (p - a i)| ≤ δ / 2 ^ (k + 2) := fun k ↦ by
        have h1 := (hy₁_mem k).1
        have h2 := (hy₂_mem k).2
        have htk := ht k
        rw [abs_le]
        constructor <;> linarith
      have hle0 : |t - (p - a i)| ≤ 0 :=
        ge_of_tendsto hpow_zero (Filter.Eventually.of_forall habs)
      have h0 : t - (p - a i) = 0 := abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
      linarith
    · rintro rfl k
      have h1 : (0 : ℝ) < δ / 2 ^ (k + 3) := by positivity
      exact ⟨by linarith [(hy₁_mem k).2], by linarith [(hy₂_mem k).1]⟩
  have hB_tend (i : Fin n) :
      Tendsto (fun k : ℕ ↦ μ (Ioc (y₁ k - b i) (y₂ k - b i))) atTop (𝓝 (μ {p - b i})) := by
    rw [← hB_inter i]
    apply MeasureTheory.tendsto_measure_iInter_atTop
    · intro k; exact measurableSet_Ioc.nullMeasurableSet
    · intro k l hkl
      exact Set.Ioc_subset_Ioc (sub_le_sub_right (hy₁_mono hkl) _)
        (sub_le_sub_right (hy₂_anti hkl) _)
    · refine ⟨0, ?_⟩
      exact (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have hD_tend (i : Fin n) :
      Tendsto (fun k : ℕ ↦ μ (Ico (y₁ k - a i) (y₂ k - a i))) atTop (𝓝 (μ {p - a i})) := by
    rw [← hD_inter i]
    apply MeasureTheory.tendsto_measure_iInter_atTop
    · intro k; exact measurableSet_Ico.nullMeasurableSet
    · intro k l hkl
      exact Set.Ico_subset_Ico (sub_le_sub_right (hy₁_mono hkl) _)
        (sub_le_sub_right (hy₂_anti hkl) _)
    · refine ⟨0, ?_⟩
      exact (lt_of_le_of_lt (measure_mono Set.Ico_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have heq_k (k : ℕ) :
      ∑ i : Fin n, μ (Ioc (y₁ k - b i) (y₂ k - b i)) =
        ∑ i : Fin n, μ (Ico (y₁ k - a i) (y₂ k - a i)) := by
    apply hdiff (hy₁_eq k) (hy₂_eq k)
    · have h1 : (0 : ℝ) < δ / 2 ^ (k + 3) := by positivity
      linarith [(hy₁_mem k).2, (hy₂_mem k).1]
    · have hpow : (4 : ℝ) ≤ 2 ^ (k + 2) := by
        have : (2 : ℝ) ^ 2 ≤ 2 ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 k)
        linarith
      have hdiv : δ / 2 ^ (k + 2) ≤ δ / 4 :=
        div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hpow
      linarith [(hy₁_mem k).1, (hy₂_mem k).2]
  have hsumB : Tendsto (fun k ↦ ∑ i : Fin n, μ (Ioc (y₁ k - b i) (y₂ k - b i))) atTop
      (𝓝 (∑ i : Fin n, μ {p - b i})) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hB_tend i
  have hsumD : Tendsto (fun k ↦ ∑ i : Fin n, μ (Ico (y₁ k - a i) (y₂ k - a i))) atTop
      (𝓝 (∑ i : Fin n, μ {p - a i})) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hD_tend i
  exact (tendsto_nhds_unique (hsumB.congr heq_k) hsumD).symm

private theorem signed_semigroup_support {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j)
    (W : ℝ → ℝ≥0∞)
    (hbal : ∀ p : ℝ, ∑ i, W (p - a i) = ∑ i, W (p - b i))
    (hdisj : ∀ t : ℝ, t ≠ 0 → W t ≠ 0 → ∀ x ∈ (⋃ i, Ioo (a i) (b i)),
      x - t ∉ (⋃ i, Ioo (a i) (b i))) :
    ∀ t : ℝ, W t ≠ 0 →
      t = 0 ∨
      (0 < t ∧ ∃ c : Fin n → ℕ, t = ∑ j, (c j : ℝ) * (b j - a j)) ∨
      (t < 0 ∧ ∃ c : Fin n → ℕ, t = -(∑ j, (c j : ℝ) * (b j - a j))) := by
  let Ω := ⋃ i, Ioo (a i) (b i)
  let L (j : Fin n) : ℝ := b j - a j
  let Lmin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ L
  have hLpos (j : Fin n) : 0 < L j := sub_pos.mpr (ha j)
  have hLmin_pos : 0 < Lmin :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hLpos j
  have hLmin_le (j : Fin n) : Lmin ≤ L j := Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨hmin, hmax⟩ := endpoint_order ha hb hn
  let i₀ : Fin n := ⟨0, hn⟩
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hnocross_right (s : ℝ) (hs : W s ≠ 0) (j : Fin n) :
      ¬ (a j + s < b ilast ∧ b ilast < b j + s) := by
    rintro ⟨h1, h2⟩
    have hsne : s ≠ 0 := by
      intro h0
      subst h0
      linarith [hmax j]
    let m := max (a ilast) (a j + s)
    have hm : m < b ilast := max_lt (ha ilast) h1
    let x := (m + b ilast) / 2
    have hxΩ : x ∈ Ω :=
      Set.mem_iUnion.mpr ⟨ilast, by dsimp [x, m]; linarith [le_max_left (a ilast) (a j + s)],
        by dsimp [x]; linarith⟩
    have hxsΩ : x - s ∈ Ω :=
      Set.mem_iUnion.mpr ⟨j, by dsimp [x, m]; linarith [le_max_right (a ilast) (a j + s)],
        by dsimp [x]; linarith⟩
    exact hdisj s hsne hs x hxΩ hxsΩ
  have hnocross_left (s : ℝ) (hs : W s ≠ 0) (j : Fin n) :
      ¬ (a j + s < a i₀ ∧ a i₀ < b j + s) := by
    rintro ⟨h1, h2⟩
    have hsne : s ≠ 0 := by
      intro h0
      subst h0
      linarith [hmin j]
    let m := min (b i₀) (b j + s)
    have hm : a i₀ < m := lt_min (ha i₀) h2
    let x := (a i₀ + m) / 2
    have hxΩ : x ∈ Ω :=
      Set.mem_iUnion.mpr ⟨i₀, by dsimp [x]; linarith,
        by dsimp [x, m]; linarith [min_le_left (b i₀) (b j + s)]⟩
    have hxsΩ : x - s ∈ Ω :=
      Set.mem_iUnion.mpr ⟨j, by dsimp [x]; linarith,
        by dsimp [x, m]; linarith [min_le_right (b i₀) (b j + s)]⟩
    exact hdisj s hsne hs x hxΩ hxsΩ
  have hpos_ind : ∀ (m : ℕ) (x : ℝ), b ilast ≤ x → x < b ilast + (m : ℝ) * Lmin →
      (∃ k, W (x - a k) ≠ 0) → ∃ c : Fin n → ℕ, x = b ilast + ∑ j, (c j : ℝ) * L j := by
    intro m
    induction m with
    | zero =>
      intro x hx₁ hx₂ _
      simp at hx₂
      linarith
    | succ m ih =>
      intro x hx₁ hx₂ ⟨k, hk⟩
      by_cases hxeq : x = b ilast
      · refine ⟨0, by simp [hxeq]⟩
      · have hxgt : b ilast < x := lt_of_le_of_ne hx₁ (Ne.symm hxeq)
        have hsum_ne : ∑ j, W (x - b j) ≠ 0 := by
          rw [← hbal x]
          intro h0
          exact hk ((Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_univ k))
        have hexj : ∃ j, W (x - b j) ≠ 0 := by
          by_contra h
          push Not at h
          exact hsum_ne (Finset.sum_eq_zero fun j _ ↦ h j)
        obtain ⟨j, hj⟩ := hexj
        let s := x - b j
        let x' := a j + s
        have hx'eq : x' = x - L j := by dsimp [x', s, L]; ring
        have hx'ge : b ilast ≤ x' := by
          by_contra hlt
          push Not at hlt
          exact hnocross_right s hj j ⟨hlt, by dsimp [s]; linarith⟩
        have hx'lt : x' < b ilast + (m : ℝ) * Lmin := by
          have := hLmin_le j
          push_cast at hx₂
          linarith
        obtain ⟨c', hc'⟩ := ih x' hx'ge hx'lt ⟨j, by simpa [x', s] using hj⟩
        refine ⟨fun i ↦ if i = j then c' i + 1 else c' i, ?_⟩
        have hsum : (∑ i : Fin n, ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
            (∑ i : Fin n, (c' i : ℝ) * L i) + L j := by
          have h1 : ∀ i : Fin n,
              ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i =
                (c' i : ℝ) * L i + if i = j then L i else 0 := by
            intro i
            split_ifs <;> push_cast <;> ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum]
        linarith
  have hneg_ind : ∀ (m : ℕ) (y : ℝ), y ≤ a i₀ → a i₀ - (m : ℝ) * Lmin < y →
      (∃ k, W (y - b k) ≠ 0) → ∃ c : Fin n → ℕ, y = a i₀ - ∑ j, (c j : ℝ) * L j := by
    intro m
    induction m with
    | zero =>
      intro y hy₁ hy₂ _
      simp at hy₂
      linarith
    | succ m ih =>
      intro y hy₁ hy₂ ⟨k, hk⟩
      by_cases hyeq : y = a i₀
      · refine ⟨0, by simp [hyeq]⟩
      · have hylt : y < a i₀ := lt_of_le_of_ne hy₁ hyeq
        have hsum_ne : ∑ j, W (y - a j) ≠ 0 := by
          rw [hbal y]
          intro h0
          exact hk ((Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_univ k))
        have hexj : ∃ j, W (y - a j) ≠ 0 := by
          by_contra h
          push Not at h
          exact hsum_ne (Finset.sum_eq_zero fun j _ ↦ h j)
        obtain ⟨j, hj⟩ := hexj
        let s := y - a j
        let y' := b j + s
        have hy'eq : y' = y + L j := by dsimp [y', s, L]; ring
        have hy'le : y' ≤ a i₀ := by
          by_contra hgt
          push Not at hgt
          exact hnocross_left s hj j ⟨by dsimp [s]; linarith, hgt⟩
        have hy'gt : a i₀ - (m : ℝ) * Lmin < y' := by
          have := hLmin_le j
          push_cast at hy₂
          linarith
        obtain ⟨c', hc'⟩ := ih y' hy'le hy'gt ⟨j, by simpa [y', s] using hj⟩
        refine ⟨fun i ↦ if i = j then c' i + 1 else c' i, ?_⟩
        have hsum : (∑ i : Fin n, ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
            (∑ i : Fin n, (c' i : ℝ) * L i) + L j := by
          have h1 : ∀ i : Fin n,
              ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i =
                (c' i : ℝ) * L i + if i = j then L i else 0 := by
            intro i
            split_ifs <;> push_cast <;> ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum]
        linarith
  intro t ht
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · right; right
    refine ⟨hneg, ?_⟩
    have htle : t ≤ -(b i₀ - a i₀) := by
      by_contra hgt
      push Not at hgt
      let x := (a i₀ + b i₀ + t) / 2
      have hxΩ : x ∈ Ω := Set.mem_iUnion.mpr ⟨i₀, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have hxtΩ : x - t ∈ Ω :=
        Set.mem_iUnion.mpr ⟨i₀, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact hdisj t hneg.ne ht x hxΩ hxtΩ
    let y := b i₀ + t
    have hyle : y ≤ a i₀ := by dsimp [y]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((a i₀ - y) / Lmin)
    have hygt : a i₀ - (m : ℝ) * Lmin < y := by
      have := (div_lt_iff₀ hLmin_pos).mp hm
      linarith
    obtain ⟨c', hc'⟩ := hneg_ind m y hyle hygt ⟨i₀, by simpa [y] using ht⟩
    refine ⟨fun i ↦ if i = i₀ then c' i + 1 else c' i, ?_⟩
    have hsum : (∑ i : Fin n, ((if i = i₀ then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
        (∑ i : Fin n, (c' i : ℝ) * L i) + L i₀ := by
      have h1 : ∀ i : Fin n,
          ((if i = i₀ then c' i + 1 else c' i : ℕ) : ℝ) * L i =
            (c' i : ℝ) * L i + if i = i₀ then L i else 0 := by
        intro i
        split_ifs <;> push_cast <;> ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    dsimp [y, L] at hc' ⊢
    linarith
  · exact Or.inl rfl
  · right; left
    refine ⟨hpos, ?_⟩
    have htge : b ilast - a ilast ≤ t := by
      by_contra hlt
      push Not at hlt
      let x := (a ilast + t + b ilast) / 2
      have hxΩ : x ∈ Ω :=
        Set.mem_iUnion.mpr ⟨ilast, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have hxtΩ : x - t ∈ Ω :=
        Set.mem_iUnion.mpr ⟨ilast, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact hdisj t hpos.ne' ht x hxΩ hxtΩ
    let x := a ilast + t
    have hxge : b ilast ≤ x := by dsimp [x]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((x - b ilast) / Lmin)
    have hxlt : x < b ilast + (m : ℝ) * Lmin := by
      have := (div_lt_iff₀ hLmin_pos).mp hm
      linarith
    obtain ⟨c', hc'⟩ := hpos_ind m x hxge hxlt ⟨ilast, by simpa [x] using ht⟩
    refine ⟨fun i ↦ if i = ilast then c' i + 1 else c' i, ?_⟩
    have hsum : (∑ i : Fin n, ((if i = ilast then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
        (∑ i : Fin n, (c' i : ℝ) * L i) + L ilast := by
      have h1 : ∀ i : Fin n,
          ((if i = ilast then c' i + 1 else c' i : ℕ) : ℝ) * L i =
            (c' i : ℝ) * L i + if i = ilast then L i else 0 := by
        intro i
        split_ifs <;> push_cast <;> ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    dsimp [x, L] at hc' ⊢
    linarith

private theorem prove_H1 : OMA.R_WeakTiling_problem_4_2_R1.H1 := by
  intro n hn3 a b ha hb ν hν
  have hn : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  let Ω := ⋃ i, Ioo (a i) (b i)
  let μ := Measure.dirac (0 : ℝ) + ν
  let W : ℝ → ℝ≥0∞ := fun t ↦ μ {t}
  obtain ⟨hμ_lf, _, hμ_ae⟩ := weak_tiling_measure_ae hn a b ha hb ν hν
  have : IsLocallyFiniteMeasure μ := hμ_lf
  have hvan : ∀ᵐ y ∂volume, y ∈ Ω → ν {t : ℝ | y - t ∈ Ω} = 0 :=
    hμ_ae.mono fun _ h ↦ h.2
  have hμ1_ae : ∀ᵐ y ∂volume, μ {t : ℝ | y - t ∈ Ω} = 1 :=
    hμ_ae.mono fun _ h ↦ h.1
  have hbal : ∀ p : ℝ, ∑ i, W (p - a i) = ∑ i, W (p - b i) :=
    atomic_balance hn a b ha hb μ hμ1_ae
  have hν0_at : ∀ x ∈ Ω, ∀ t : ℝ, x - t ∈ Ω → ν {t} = 0 :=
    fun _ hx _ hxt ↦ nu_singleton_eq_zero_of_diff a b ν hvan hx hxt
  have hW0 : W 0 = 1 := by
    let x₀ := (a i₀ + b i₀) / 2
    have hx₀ : x₀ ∈ Ω :=
      Set.mem_iUnion.mpr ⟨i₀, by dsimp [x₀]; linarith [ha i₀], by dsimp [x₀]; linarith [ha i₀]⟩
    have hν0 : ν {0} = 0 := hν0_at x₀ hx₀ 0 (by simpa using hx₀)
    simp [W, μ, Measure.add_apply, hν0]
  have hWfin (t : ℝ) : W t ≠ ⊤ := isCompact_singleton.measure_lt_top.ne
  have hdisj (t : ℝ) (ht : t ≠ 0) (hWt : W t ≠ 0) (x : ℝ) (hx : x ∈ Ω) (hxt : x - t ∈ Ω) :
      False := by
    have hνt : ν {t} = W t := by
      simp [W, μ, Measure.add_apply, Pi.single_eq_of_ne ht.symm]
    exact hWt (hνt.symm.trans (hν0_at x hx t hxt))
  have hsemigroup := signed_semigroup_support hn a b ha hb W hbal hdisj
  let L (j : Fin n) : ℝ := b j - a j
  let E : Set ℝ := Set.range fun p : (Fin n × (Fin n → ℤ)) × Bool ↦
    (if p.2 then a p.1.1 else b p.1.1) + ∑ j, (p.1.2 j : ℝ) * L j
  have hE_count : E.Countable := Set.countable_range _
  have hE_zero : volume E = 0 := hE_count.measure_zero volume
  have hex_z₀ : ∃ z₀ ∈ Ioo (a i₀) (b i₀), z₀ ∉ E := by
    have hpos : volume (Ioo (a i₀) (b i₀)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero volume
        ⟨(a i₀ + b i₀) / 2, by constructor <;> linarith [ha i₀]⟩
    by_contra hall
    push Not at hall
    exact hpos (le_antisymm ((measure_mono hall).trans (le_of_eq hE_zero)) zero_le)
  obtain ⟨z₀, hz₀_mem, hz₀_notE⟩ := hex_z₀
  let f : Fin (2 * n + 1) → ℝ := fun idx ↦
    if h1 : idx.val < n then a ⟨idx.val, h1⟩
    else if h2 : idx.val < 2 * n then b ⟨idx.val - n, by omega⟩
    else z₀
  obtain ⟨d, r, c, hind, hrep⟩ := exists_int_basis (2 * n + 1) f
  let u : Fin n → Fin d → ℤ := fun i ↦ c ⟨i.val, by omega⟩
  let v : Fin n → Fin d → ℤ := fun i ↦ c ⟨n + i.val, by omega⟩
  let z : Fin d → ℤ := c ⟨2 * n, by omega⟩
  let x : (Fin d → ℤ) → ℝ := fun p ↦ ∑ k, (p k : ℝ) * r k
  have hx_add (p q : Fin d → ℤ) : x (p + q) = x p + x q := by
    simp [x, add_mul, Finset.sum_add_distrib]
  have hx_sub (p q : Fin d → ℤ) : x (p - q) = x p - x q := by
    simp [x, sub_mul, Finset.sum_sub_distrib]
  have hx_neg (p : Fin d → ℤ) : x (-p) = -x p := by
    simp [x, Finset.sum_neg_distrib]
  have hx_zero : x 0 = 0 := by simp [x]
  have hx_inj : Function.Injective x := by
    intro p q hpq
    have h0 : ∑ k, (((p k - q k : ℤ) : ℚ) : ℝ) * r k = 0 := by
      have : ∑ k, ((p k : ℝ) - (q k : ℝ)) * r k = 0 := by
        simpa only [x, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hpq
      push_cast
      exact this
    funext k
    have hk := hind (fun k ↦ ((p k - q k : ℤ) : ℚ)) h0 k
    have hk' : p k - q k = 0 := by exact_mod_cast hk
    omega
  have hu (i : Fin n) : x (u i) = a i := by
    have h := hrep ⟨i.val, by omega⟩
    simpa [x, u, f, i.isLt] using h
  have hv (i : Fin n) : x (v i) = b i := by
    have h := hrep ⟨n + i.val, by omega⟩
    have h1 : ¬ (n + i.val < n) := by omega
    have h2 : n + i.val < 2 * n := by omega
    have h3 : (⟨n + i.val - n, by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    simpa [x, v, f, h1, h2, h3] using h
  have hz : x z = z₀ := by
    have h := hrep ⟨2 * n, by omega⟩
    have h1 : ¬ (2 * n < n) := by omega
    have h2 : ¬ (2 * n < 2 * n) := by omega
    simpa [x, z, f, h1, h2] using h
  let ell : Fin n → Fin d → ℤ := fun j ↦ v j - u j
  have hell (j : Fin n) : x (ell j) = L j := by
    rw [show ell j = v j - u j from rfl, hx_sub, hv, hu]
  have hx_sum_nat (g : Fin n → ℕ) :
      x (∑ j : Fin n, fun k ↦ (g j : ℤ) * ell j k) = ∑ j : Fin n, (g j : ℝ) * L j := by
    have hlin : ∀ (s : Finset (Fin n)),
        x (∑ j ∈ s, fun k ↦ (g j : ℤ) * ell j k) = ∑ j ∈ s, (g j : ℝ) * L j := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [x]
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, Finset.sum_insert hjs, hx_add, ih]
        congr 1
        rw [← hell j]
        simp only [x, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    exact hlin Finset.univ
  let Lmin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ L
  have hLpos (j : Fin n) : 0 < L j := sub_pos.mpr (ha j)
  have hLmin_pos : 0 < Lmin :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hLpos j
  have hLmin_le (j : Fin n) : Lmin ≤ L j := Finset.inf'_le _ (Finset.mem_univ j)
  let M : ℝ := 1 + ∑ j : Fin n, ∑ k : Fin d, |(ell j k : ℝ)|
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ j : Fin n, ∑ k : Fin d, |(ell j k : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [M]
    linarith
  have hM_ge (j : Fin n) : ∑ k : Fin d, |(ell j k : ℝ)| ≤ M := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin n ↦ ∑ k : Fin d, |(ell i k : ℝ)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp [M]
    linarith
  let D : ℝ := M / Lmin
  have hD_pos : 0 < D := div_pos hM_pos hLmin_pos
  let w : (Fin d → ℤ) → ℝ≥0∞ := fun p ↦ W (x p)
  refine ⟨d, r, u, v, z, w, D, hD_pos, hu, hv, fun p ↦ hWfin (x p), ?_, ?_, ?_, ?_, ?_⟩
  · change W (x 0) = 1
    rw [hx_zero]
    exact hW0
  · intro p hwp
    have hbound_nat (g : Fin n → ℕ) :
        (∑ k : Fin d, |(∑ j : Fin n, (g j : ℝ) * (ell j k : ℝ))|) ≤
          D * (∑ j : Fin n, (g j : ℝ) * L j) := by
      calc
        ∑ k : Fin d, |∑ j : Fin n, (g j : ℝ) * (ell j k : ℝ)|
            ≤ ∑ k : Fin d, ∑ j : Fin n, |(g j : ℝ) * (ell j k : ℝ)| :=
              Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, ∑ k : Fin d, (g j : ℝ) * |(ell j k : ℝ)| := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro k _
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (g j))]
        _ = ∑ j : Fin n, (g j : ℝ) * ∑ k : Fin d, |(ell j k : ℝ)| := by
              apply Finset.sum_congr rfl
              intro j _
              rw [← Finset.mul_sum]
        _ ≤ ∑ j : Fin n, (g j : ℝ) * M := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (hM_ge j) (Nat.cast_nonneg (g j))
        _ = D * ∑ j : Fin n, (g j : ℝ) * Lmin := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              dsimp [D]
              field_simp [hLmin_pos.ne']
        _ ≤ D * ∑ j : Fin n, (g j : ℝ) * L j := by
              apply mul_le_mul_of_nonneg_left _ hD_pos.le
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (hLmin_le j) (Nat.cast_nonneg (g j))
    rcases hsemigroup (x p) hwp with hx0 | ⟨hxpos, g, hg⟩ | ⟨hxneg, g, hg⟩
    · have hp0 : p = 0 := hx_inj (hx0.trans hx_zero.symm)
      subst hp0
      simp
    · have hp_eq : p = ∑ j : Fin n, fun k ↦ (g j : ℤ) * ell j k :=
        hx_inj (hg.trans (hx_sum_nat g).symm)
      have hcoord (k : Fin d) : (p k : ℝ) = ∑ j : Fin n, (g j : ℝ) * (ell j k : ℝ) := by
        rw [hp_eq]
        simp [Finset.sum_apply]
      calc
        ∑ k : Fin d, |(p k : ℝ)|
            = ∑ k : Fin d, |∑ j : Fin n, (g j : ℝ) * (ell j k : ℝ)| := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hcoord k]
        _ ≤ D * ∑ j : Fin n, (g j : ℝ) * L j := hbound_nat g
        _ = D * |x p| := by rw [← hg, abs_of_pos hxpos]
    · have hp_eq : p = -(∑ j : Fin n, fun k ↦ (g j : ℤ) * ell j k) :=
        hx_inj (by rw [hx_neg, hx_sum_nat]; exact hg)
      have hcoord (k : Fin d) : (p k : ℝ) = -(∑ j : Fin n, (g j : ℝ) * (ell j k : ℝ)) := by
        rw [hp_eq]
        simp [Finset.sum_apply]
      calc
        ∑ k : Fin d, |(p k : ℝ)|
            = ∑ k : Fin d, |∑ j : Fin n, (g j : ℝ) * (ell j k : ℝ)| := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hcoord k, abs_neg]
        _ ≤ D * ∑ j : Fin n, (g j : ℝ) * L j := hbound_nat g
        _ = D * |x p| := by rw [abs_of_neg hxneg, hg, neg_neg]
  · intro p
    have h1 : ∑ i : Fin n, w (p - u i) = ∑ i : Fin n, W (x p - a i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      rw [hx_sub, hu]
    have h2 : ∑ i : Fin n, w (p - v i) = ∑ i : Fin n, W (x p - b i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      rw [hx_sub, hv]
    rw [h1, h2]
    exact hbal (x p)
  · exact ⟨i₀, by change a i₀ < x z; rw [hz]; exact hz₀_mem.1,
      by change x z < b i₀; rw [hz]; exact hz₀_mem.2⟩
  · intro p hp hwp i
    change x z < a i + x p ∨ b i + x p < x z
    rw [hz]
    have hxp_ne : x p ≠ 0 := fun h ↦ hp (hx_inj (h.trans hx_zero.symm))
    have hnot_in : ¬ (a i + x p < z₀ ∧ z₀ < b i + x p) := by
      rintro ⟨h1, h2⟩
      have hzΩ : z₀ ∈ Ω := Set.mem_iUnion.mpr ⟨i₀, hz₀_mem⟩
      have hztΩ : z₀ - x p ∈ Ω := Set.mem_iUnion.mpr ⟨i, by linarith, by linarith⟩
      exact hdisj (x p) hxp_ne hwp z₀ hzΩ hztΩ
    have hex_int : ∃ g : Fin n → ℤ, x p = ∑ j, (g j : ℝ) * L j := by
      rcases hsemigroup (x p) hwp with hx0 | ⟨_, g, hg⟩ | ⟨_, g, hg⟩
      · exact (hxp_ne hx0).elim
      · exact ⟨fun j ↦ (g j : ℤ), by simpa using hg⟩
      · exact ⟨fun j ↦ -((g j : ℤ)), by simp [hg, Finset.sum_neg_distrib, L]⟩
    obtain ⟨g, hg⟩ := hex_int
    have hnea : z₀ ≠ a i + x p := fun h ↦
      hz₀_notE ⟨((i, g), true), by simpa [hg] using h.symm⟩
    have hneb : z₀ ≠ b i + x p := fun h ↦
      hz₀_notE ⟨((i, g), false), by simpa [hg] using h.symm⟩
    rcases lt_or_gt_of_ne hnea with h | h
    · exact Or.inl h
    · rcases lt_or_gt_of_ne hneb with h' | h'
      · exact (hnot_in ⟨h, h'⟩).elim
      · exact Or.inr h'

end WeakTilingModel

end NeonProof

theorem OMA.solution : OMA.R_WeakTiling_problem_4_2_R1.H1 :=
  NeonProof.prove_H1
