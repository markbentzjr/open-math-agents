import OMAStatements.S_mo_428780
import Mathlib

open OMA.S_mo_428780 Real

private lemma deriv_cos_mul (c : ℝ) :
    deriv (fun x => cos (c * x)) = fun x => -(c * sin (c * x)) := by
  funext x
  have h := ((hasDerivAt_id x).const_mul c).cos
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private lemma deriv_sin_mul (c : ℝ) :
    deriv (fun x => -(c * sin (c * x))) = fun x => -(c ^ 2 * cos (c * x)) := by
  funext x
  have h := (((hasDerivAt_id x).const_mul c).sin.const_mul c).neg
  simp only [id, mul_one] at h
  rw [show (fun x => -(c * sin (c * x))) = -(fun y => c * sin (c * y)) from rfl, h.deriv]
  ring

private lemma deriv_cos_mul' (c : ℝ) :
    deriv (fun x => -(c ^ 2 * cos (c * x))) = fun x => c ^ 3 * sin (c * x) := by
  funext x
  have h := (((hasDerivAt_id x).const_mul c).cos.const_mul (c ^ 2)).neg
  simp only [id, mul_one] at h
  rw [show (fun x => -(c ^ 2 * cos (c * x))) = -(fun y => c ^ 2 * cos (c * y)) from rfl, h.deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_428780.main := by
  rintro ⟨B, hB⟩
  set m : ℕ := B + 1 with hm
  have hm0 : (0 : ℝ) < m := by positivity
  set c : ℝ := π * m with hc
  set f : ℝ → ℝ := fun x => cos (c * x) with hf
  have hd1 : deriv f = fun x => -(c * sin (c * x)) := deriv_cos_mul c
  have hd2 : iteratedDeriv 2 f = fun x => -(c ^ 2 * cos (c * x)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_sin_mul]
  have hd3 : iteratedDeriv 3 f = fun x => c ^ 3 * sin (c * x) := by
    rw [iteratedDeriv_succ, hd2, deriv_cos_mul']
  have hana : AnalyticOnNhd ℝ f (Set.Icc 0 1) := by
    intro x _
    exact Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
  have hne : ∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ 0 := ⟨0, by simp, by simp [hf]⟩
  have hode : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv 3 f x * f x - iteratedDeriv 2 f x * deriv f x = 0 := by
    intro x _
    rw [hd3, hd2, hd1]
    simp only [hf]
    ring
  have hle := hB f hana hne hode
  -- zeros z k = (k + 1/2) / m and nonzeros (k + 1) / m
  set z : ℕ → ℝ := fun k => ((k : ℝ) + 1 / 2) / m with hz
  have hfz : ∀ k : ℕ, f (z k) = 0 := by
    intro k
    simp only [hf, hz, hc]
    have : π * (m : ℝ) * (((k : ℝ) + 1 / 2) / m) = (2 * (k : ℝ) + 1) * π / 2 := by
      field_simp
    rw [this]
    exact Real.cos_eq_zero_iff.mpr ⟨(k : ℤ), by push_cast; ring⟩
  have hfw : ∀ k : ℕ, f (((k : ℝ) + 1) / m) ≠ 0 := by
    intro k
    simp only [hf, hc]
    have : π * (m : ℝ) * (((k : ℝ) + 1) / m) = ((k + 1 : ℕ) : ℤ) * π := by
      field_simp
      push_cast
      ring
    rw [this, Real.cos_int_mul_pi]
    exact zpow_ne_zero _ (by norm_num)
  have hzmem : ∀ k < m, z k ∈ zeroSet f := by
    intro k hk
    refine ⟨⟨by positivity, ?_⟩, hfz k⟩
    rw [div_le_one hm0]
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    linarith
  set comp : ℕ → Set ℝ := fun k => connectedComponentIn (zeroSet f) (z k) with hcomp
  have hinj : ∀ k < m, ∀ l < m, comp k = comp l → k = l := by
    intro k hk l hl hkl
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    all_goals
      first
      | (have hlt : k < l := h)
      | (have hlt : l < k := h)
    · -- k < l
      have hzl : z l ∈ comp k := by
        rw [hkl]; exact mem_connectedComponentIn (hzmem l hl)
      have hzk : z k ∈ comp k := mem_connectedComponentIn (hzmem k hk)
      have hsub : Set.Icc (z k) (z l) ⊆ comp k :=
        (isPreconnected_connectedComponentIn).Icc_subset hzk hzl
      have hw : ((k : ℝ) + 1) / m ∈ Set.Icc (z k) (z l) := by
        have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlt
        constructor
        · exact div_le_div_of_nonneg_right (by linarith) hm0.le
        · exact div_le_div_of_nonneg_right (by linarith) hm0.le
      have := connectedComponentIn_subset _ _ (hsub hw)
      exact hfw k this.2
    · -- l < k
      have hzk : z k ∈ comp l := by
        rw [← hkl]; exact mem_connectedComponentIn (hzmem k hk)
      have hzl : z l ∈ comp l := mem_connectedComponentIn (hzmem l hl)
      have hsub : Set.Icc (z l) (z k) ⊆ comp l :=
        (isPreconnected_connectedComponentIn).Icc_subset hzl hzk
      have hw : ((l : ℝ) + 1) / m ∈ Set.Icc (z l) (z k) := by
        have hkl' : (l : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        constructor
        · exact div_le_div_of_nonneg_right (by linarith) hm0.le
        · exact div_le_div_of_nonneg_right (by linarith) hm0.le
      have := connectedComponentIn_subset _ _ (hsub hw)
      exact hfw l this.2
  have hsubset : ((Finset.range m).image comp : Set (Set ℝ)) ⊆ zeroComponents f := by
    intro C hC
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hC
    obtain ⟨k, hk, rfl⟩ := hC
    exact ⟨z k, hzmem k hk, rfl⟩
  have hcard : ((Finset.range m).image comp).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk l hl hkl
    exact hinj k (by simpa using hk) l (by simpa using hl) hkl
  have h1 := Set.encard_le_encard hsubset
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at h1
  have h2 : ((m : ℕ) : ℕ∞) ≤ (B : ℕ∞) := h1.trans hle
  have h3 : m ≤ B := by exact_mod_cast h2
  omega
