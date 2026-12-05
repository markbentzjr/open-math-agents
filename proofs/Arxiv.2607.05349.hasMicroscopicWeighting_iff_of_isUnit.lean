import FormalConjectures.Arxiv.«2607.05349».MicroscopicWeighting

/-!
# Proof of Theorem 3.8 (`hasMicroscopicWeighting_iff_of_isUnit`)

When `D = distanceMatrix X` is invertible, set `v = D⁻¹ *ᵥ 1` and `s = ∑ i, v i`.
1. `HasFiniteConcentration D ↔ s ≠ 0` (the unique candidate gauging is `s⁻¹ • v`).
2. `t ↦ det (similarityMatrix X t)` is real-analytic on `ℝ` and tends to `1` as `t → ∞`, so by
   the identity theorem `similarityMatrix X t` is invertible eventually as `t → 0⁺`.
3. Writing `similarityMatrix X t = J - t • A t` with `A t → D` as `t → 0⁺`:
   - If `s ≠ 0`, `u t = (A t)⁻¹ *ᵥ 1 → v` satisfies `Z t *ᵥ u t = (∑ u t - t) • 1`, so
     `weighting X t = (∑ u t - t)⁻¹ • u t → s⁻¹ • v`.
   - If `weighting X t → w` and `s = 0`, then `Z t *ᵥ weighting X t = 1` gives `∑ w = 1` in the
     limit, while dotting with `v` yields `v ⬝ᵥ (A t *ᵥ weighting X t) = 0`, hence
     `∑ w = v ⬝ᵥ (D *ᵥ w) = 0`, a contradiction.
-/

-- Original formalization by @TheWaler, PR #367.
-- Determinant-limit argument adapted from @luciusacarr’s forward implication,
-- PR #636. Continuity helpers simplified using Mathlib’s matrix inverse,
-- matrix-vector multiplication, dot-product continuity, and right-slope APIs.

open Arxiv.«2607.05349» Filter Matrix
open scoped Topology

def onesMat (X : Type*) : Matrix X X ℝ :=
  Matrix.of fun _ _ => 1

noncomputable def scaledDiffMat (X : Type*) [MetricSpace X] (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => (1 - Real.exp (-t * dist i j)) / t

variable {X : Type*} [Fintype X]

lemma onesMat_mulVec (u : X → ℝ) : onesMat X *ᵥ u = (∑ j, u j) • (1 : X → ℝ) := by
  ext i
  simp [onesMat, Matrix.mulVec, dotProduct]

lemma similarityMatrix_eq_sub [MetricSpace X] {t : ℝ} (ht : t ≠ 0) :
    similarityMatrix X t = onesMat X - t • scaledDiffMat X t := by
  ext i j
  simp [similarityMatrix, onesMat, scaledDiffMat, mul_div_cancel₀ _ ht]

lemma eq_inv_mulVec [DecidableEq X] {M : Matrix X X ℝ} (h : IsUnit M.det) {v w : X → ℝ}
    (hw : M *ᵥ v = w) : v = M⁻¹ *ᵥ w := by
  rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

lemma tendsto_mulVec {l : Filter ℝ} {M : ℝ → Matrix X X ℝ} {M0 : Matrix X X ℝ} {u : ℝ → X → ℝ}
    {u0 : X → ℝ} (hM : Tendsto M l (𝓝 M0)) (hu : Tendsto u l (𝓝 u0)) :
    Tendsto (fun t => M t *ᵥ u t) l (𝓝 (M0 *ᵥ u0)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hM.prodMk_nhds hu)

theorem OMA.solution : type_of% @Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit := by
  intro X _ _ _ _ h
  set D := distanceMatrix X
  set v := D⁻¹ *ᵥ (1 : X → ℝ)
  set s := ∑ i, v i
  have hDv : D *ᵥ v = 1 := by simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D h, Matrix.one_mulVec]
  have hZ_unit : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (similarityMatrix X t).det := by
    let f := fun t => (similarityMatrix X t).det
    have ha : AnalyticOnNhd ℝ f Set.univ := by
      intro t _
      rw [show f = fun t => ∑ σ : Equiv.Perm X, (Equiv.Perm.sign σ : ℝ) *
          ∏ i, Real.exp (-t * dist (σ i) i) by ext t; simp [f, Matrix.det_apply, similarityMatrix, Units.smul_def]]
      fun_prop
    have hmat : Tendsto (similarityMatrix X) atTop (𝓝 1) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      rcases eq_or_ne i j with rfl | hij
      · simp [similarityMatrix]
      · simpa [similarityMatrix, Function.comp_def, Matrix.one_apply, hij] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (dist_pos.2 hij))
    have hlim : Tendsto f atTop (𝓝 1) := by
      simpa [f, Function.comp_def] using (continuous_id.matrix_det.tendsto 1).comp hmat
    rcases (ha 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨t, ht⟩ := (hlim.eventually_ne one_ne_zero).exists
      exact (ht (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h trivial)).elim
    · exact (h.filter_mono (nhdsGT_le_nhdsNE 0)).mono fun _ => isUnit_iff_ne_zero.2
  have hA_lim : Tendsto (scaledDiffMat X) (𝓝[>] 0) (𝓝 D) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * dist i j)) (-dist i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (dist i j)).exp
    simpa [scaledDiffMat, D, distanceMatrix, sub_eq_add_neg, div_eq_mul_inv, mul_comm, add_comm] using
      hd.neg.tendsto_slope_zero_right
  have hFC : HasFiniteConcentration D ↔ s ≠ 0 := by
    constructor
    · rintro ⟨g, c, hsum, hDg⟩ hs
      rw [eq_inv_mulVec h hDg, show Function.const X c = c • (1 : X → ℝ) by ext; simp, Matrix.mulVec_smul] at hsum
      simp [← Finset.mul_sum, v, s] at hsum hs
      simp [hs] at hsum
    · exact fun hs => ⟨s⁻¹ • v, s⁻¹, by simp [← Finset.mul_sum, v, s] at hs ⊢; exact inv_mul_cancel₀ hs,
        by rw [Matrix.mulVec_smul, hDv]; ext; simp⟩
  rw [hFC]
  constructor
  · rintro ⟨w, hw⟩ hs
    have hZw_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), similarityMatrix X t *ᵥ weighting X t = 1 := by
      filter_upwards [hZ_unit] with t ht
      simp only [weighting, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht, Matrix.one_mulVec]
    have hJw : onesMat X *ᵥ w = 1 :=
      tendsto_nhds_unique (tendsto_mulVec (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
        by simpa [similarityMatrix, onesMat] using ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t * dist i j)).tendsto 0).mono_left nhdsWithin_le_nhds) hw) (tendsto_const_nhds.congr' (hZw_ev.mono fun _ ht => ht.symm))
    have hv1 : v ⬝ᵥ (1 : X → ℝ) = 0 := by simpa [dotProduct, s] using hs
    have hdot_zero : v ⬝ᵥ (D *ᵥ w) = 0 := by
      refine tendsto_nhds_unique (((continuous_const.dotProduct continuous_id).tendsto _).comp
        (tendsto_mulVec hA_lim hw)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hZw_ev, self_mem_nhdsWithin] with t ht ht_pos
      rw [similarityMatrix_eq_sub ht_pos.ne', Matrix.sub_mulVec, onesMat_mulVec, Matrix.smul_mulVec] at ht
      have hdot := congr_arg (v ⬝ᵥ ·) ht
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hv1, mul_zero, zero_sub, neg_eq_zero] at hdot
      exact ((mul_eq_zero.1 hdot).resolve_left ht_pos.ne').symm
    rw [dotProduct_mulVec, ← mulVec_transpose, show Dᵀ = D from ext fun i j => dist_comm j i, hDv] at hdot_zero
    simp [dotProduct] at hdot_zero
    simpa [onesMat_mulVec, hdot_zero] using congr_fun hJw (Classical.arbitrary X)
  · intro hs
    let u : ℝ → X → ℝ := fun t => (scaledDiffMat X t)⁻¹ *ᵥ (1 : X → ℝ)
    let sf : ℝ → ℝ := fun t => ∑ i, u t i
    have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 v) :=
      tendsto_mulVec ((continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ h.ne_zero)).tendsto.comp hA_lim) tendsto_const_nhds
    have hdenom_lim : Tendsto (fun t => sf t - t) (𝓝[>] 0) (𝓝 s) := by
      simpa using (tendsto_finsetSum Finset.univ fun i _ => (tendsto_pi_nhds.1 hu_lim) i).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine ⟨s⁻¹ • v, ((hdenom_lim.inv₀ hs).smul hu_lim).congr' ?_⟩
    filter_upwards [hZ_unit, ((continuous_id.matrix_det.tendsto D).comp hA_lim).eventually_ne h.ne_zero,
      hdenom_lim.eventually_ne hs, self_mem_nhdsWithin] with t hZt hAt hd ht_pos
    have hZu : similarityMatrix X t *ᵥ u t = (sf t - t) • (1 : X → ℝ) := by
      rw [similarityMatrix_eq_sub ht_pos.ne', Matrix.sub_mulVec, onesMat_mulVec, Matrix.smul_mulVec, sub_smul]
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (scaledDiffMat X t) (isUnit_iff_ne_zero.2 hAt), Matrix.one_mulVec]
      rfl
    rw [eq_inv_mulVec hZt hZu, Matrix.mulVec_smul, ← weighting, smul_smul, inv_mul_cancel₀ hd, one_smul]
