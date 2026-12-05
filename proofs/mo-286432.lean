import OMAStatements.S_mo_286432

/-!
Disproof for mo-286432. The space is the polynomial functions inside the product space of all
real functions on the reals. It is a countable union of continuous images of second countable
spaces, so it is hereditarily Lindelof: every open set is a countable union of members of any
base, and every base generates the Borel sigma algebra. It has no countable neighbourhood base at
zero, because a product neighbourhood only inspects finitely many points and a polynomial can
vanish at those points and be 1 at another one.
-/

open Polynomial Topology Set Filter

noncomputable def OMA.mo286432_L : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) :=
  LinearMap.pi fun t => Polynomial.leval t

theorem OMA.mo286432_L_apply (p : ℝ[X]) (t : ℝ) : OMA.mo286432_L p t = p.eval t := rfl

noncomputable def OMA.mo286432_S : Submodule ℝ (ℝ → ℝ) := LinearMap.range OMA.mo286432_L

theorem OMA.mo286432_mem (d : ℕ) (a : ℕ → ℝ) :
    (fun t : ℝ => ∑ i ∈ Finset.range d, a i * t ^ i) ∈ OMA.mo286432_S := by
  refine ⟨∑ i ∈ Finset.range d, C (a i) * X ^ i, ?_⟩
  funext t
  simp [OMA.mo286432_L_apply, Polynomial.eval_finsetSum]

noncomputable def OMA.mo286432_phi (d : ℕ) (a : ℕ → ℝ) : OMA.mo286432_S :=
  ⟨fun t => ∑ i ∈ Finset.range d, a i * t ^ i, OMA.mo286432_mem d a⟩

theorem OMA.mo286432_phi_cont (d : ℕ) : Continuous (OMA.mo286432_phi d) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun t => ?_
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem OMA.mo286432_phi_surj (f : OMA.mo286432_S) : ∃ d a, OMA.mo286432_phi d a = f := by
  obtain ⟨f, p, rfl⟩ := f
  refine ⟨p.natDegree + 1, fun i => p.coeff i, ?_⟩
  apply Subtype.ext
  funext t
  simp [OMA.mo286432_phi, OMA.mo286432_L_apply, Polynomial.eval_eq_sum_range]

theorem OMA.mo286432_lindelof : HereditarilyLindelofSpace OMA.mo286432_S := by
  refine ⟨fun t _ => ?_⟩
  have ht : t = ⋃ d, OMA.mo286432_phi d '' (OMA.mo286432_phi d ⁻¹' t) := by
    ext f
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · intro hf
      obtain ⟨d, a, rfl⟩ := OMA.mo286432_phi_surj f
      exact ⟨d, a, hf, rfl⟩
    · rintro ⟨d, a, ha, rfl⟩
      exact ha
  rw [ht]
  exact isLindelof_iUnion fun d =>
    (HereditarilyLindelofSpace.isLindelof _).image (OMA.mo286432_phi_cont d)

/-- Every topological base of the space generates its Borel sigma algebra. -/
theorem OMA.mo286432_borel (B : Set (Set OMA.mo286432_S))
    (hB : TopologicalSpace.IsTopologicalBasis B) :
    MeasurableSpace.generateFrom B = borel OMA.mo286432_S := by
  have := OMA.mo286432_lindelof
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_mono fun b hb => hB.isOpen hb
  · refine MeasurableSpace.generateFrom_le fun U hU => ?_
    obtain ⟨T, hT, hTU⟩ := eq_open_union_countable
      (fun i : {b : Set OMA.mo286432_S // b ∈ B ∧ b ⊆ U} => i.1) (fun i => hB.isOpen i.2.1)
    have hU' : U = ⋃ i : {b : Set OMA.mo286432_S // b ∈ B ∧ b ⊆ U}, i.1 := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨b, hb, hxb, hbU⟩ := hB.exists_subset_of_mem_open hx hU
        exact mem_iUnion.mpr ⟨⟨b, hb, hbU⟩, hxb⟩
      · exact iUnion_subset fun i => i.2.2
    rw [hU', ← hTU]
    exact MeasurableSet.biUnion hT fun i _ => MeasurableSpace.measurableSet_generateFrom i.2.1

/-- The space is not second countable: it has no countable neighbourhood base at zero. -/
theorem OMA.mo286432_not_sc : ¬ SecondCountableTopology OMA.mo286432_S := by
  intro hsc
  obtain ⟨u, hu⟩ := (𝓝 (0 : OMA.mo286432_S)).exists_antitone_basis
  have hmem : ∀ n, ∃ I : Set ℝ, I.Finite ∧
      ∀ f : OMA.mo286432_S, (∀ a ∈ I, f.1 a = 0) → f ∈ u n := by
    intro n
    have h1 : u n ∈ 𝓝 (0 : OMA.mo286432_S) := hu.mem n
    rw [nhds_subtype_eq_comap, mem_comap] at h1
    obtain ⟨v, hv, hvu⟩ := h1
    rw [show ((0 : OMA.mo286432_S) : ℝ → ℝ) = 0 from rfl, nhds_pi, Filter.mem_pi] at hv
    obtain ⟨I, hI, t, ht, hIt⟩ := hv
    refine ⟨I, hI, fun f hf => hvu (hIt ?_)⟩
    intro a _
    show f.1 a ∈ t a
    rw [hf a (by assumption)]
    exact mem_of_mem_nhds (ht a)
  choose I hI hIu using hmem
  have hc : (⋃ n, I n).Countable := countable_iUnion fun n => (hI n).countable
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ∉ ⋃ n, I n := by
    by_contra hcon
    push Not at hcon
    exact Cardinal.not_countable_real (hc.mono fun x _ => hcon x)
  have hW : {f : OMA.mo286432_S | |f.1 s| < 1} ∈ 𝓝 (0 : OMA.mo286432_S) := by
    have hcont : Continuous fun f : OMA.mo286432_S => |f.1 s| :=
      ((continuous_apply s).comp continuous_subtype_val).abs
    exact (isOpen_lt hcont continuous_const).mem_nhds (by simp)
  obtain ⟨n, -, hn⟩ := hu.toHasBasis.mem_iff.mp hW
  have hPs : (∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval s ≠ 0 := by
    simp only [Polynomial.eval_prod, eval_sub, eval_X, eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
    rintro rfl
    exact hs (mem_iUnion.mpr ⟨n, (hI n).mem_toFinset.mp ha⟩)
  have hPa : ∀ a ∈ I n, (∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval a = 0 := by
    intro a ha
    simp only [Polynomial.eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero ((hI n).mem_toFinset.mpr ha) (sub_self a)
  have hg : ((∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval s)⁻¹ •
      (⟨OMA.mo286432_L (∏ a ∈ (hI n).toFinset, (X - C a)), _, rfl⟩ : OMA.mo286432_S) ∈ u n := by
    apply hIu
    intro a ha
    show _ * (∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval a = 0
    rw [hPa a ha, mul_zero]
  have hgW := hn hg
  have h1 : ((∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval s)⁻¹ *
      (∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval s = 1 := inv_mul_cancel₀ hPs
  have h2 : |((∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval s)⁻¹ *
      (∏ a ∈ (hI n).toFinset, (X - C a) : ℝ[X]).eval s| < 1 := hgW
  rw [h1, abs_one] at h2
  exact lt_irrefl _ h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286432.main) := by
  intro h
  exact OMA.mo286432_not_sc (h OMA.mo286432_S OMA.mo286432_borel)
