import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1

-- Step wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1

/-! The packet wave `W c` is linear in `c`. If its initial sup norm vanishes then `W c 0 = 0`
a.e., so every Fourier coefficient `c j` (`j ∈ s`) vanishes by orthonormality of the torus
characters, hence the whole wave and its spacetime norm vanish. Otherwise `N = ‖W c 0‖_∞` is
finite and positive (a trigonometric polynomial is bounded); put `c' = N⁻¹ c` and `Z = N ^ p`.
Homogeneity of `eLpNorm` and `N ^ p = N ^ (p-2) * N ^ 2` give both scaling identities. -/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace OMA.WPCTorusNormalize
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The packet wave of the R2.H2 statement. -/
def wave {d : Type} [Fintype d] {F : Type*} [Norm F] (ξ : (d → ℤ) → F)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (t : ℝ) (x : UnitAddTorus d) : ℂ :=
  ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x

variable {d : Type} [Fintype d] {F : Type*} [Norm F] (ξ : (d → ℤ) → F) (s : Finset (d → ℤ))

theorem wave_continuous (c : (d → ℤ) → ℂ) (t : ℝ) : Continuous (wave ξ s c t) := by
  unfold wave; fun_prop

theorem wave_bound (c : (d → ℤ) → ℂ) (t : ℝ) (x : UnitAddTorus d) :
    ‖wave ξ s c t x‖ ≤ ∑ j ∈ s, ‖c j‖ := by
  unfold wave
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have h1 : (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)).re = 0 := by simp
  have h2 : ‖UnitAddTorus.mFourier j x‖ = 1 := by
    simp [UnitAddTorus.mFourier, Circle.norm_coe]
  rw [h1, h2]; simp

theorem wave_smul (c : (d → ℤ) → ℂ) (a : ℂ) :
    wave ξ s (fun j => a * c j) = fun t x => a * wave ξ s c t x := by
  funext t x
  unfold wave; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem integral_mFourier_mul (j k : d → ℤ) :
    ∫ x : UnitAddTorus d, UnitAddTorus.mFourier (-j) x * UnitAddTorus.mFourier k x =
      if j = k then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d))) j k
  rw [ContinuousMap.inner_toLp] at h
  simpa [UnitAddTorus.mFourier_neg, mul_comm] using h

theorem coeff_wave_zero (c : (d → ℤ) → ℂ) (j : d → ℤ) (hj : j ∈ s) :
    ∫ x : UnitAddTorus d, UnitAddTorus.mFourier (-j) x * wave ξ s c 0 x = c j := by
  simp only [wave, Finset.mul_sum]
  rw [integral_finsetSum]
  · have e (k : d → ℤ) : ∫ x : UnitAddTorus d, UnitAddTorus.mFourier (-j) x *
        (Complex.exp (-Complex.I * (((0:ℝ)*‖ξ k‖:ℝ):ℂ)) * c k * UnitAddTorus.mFourier k x) =
        c k * if j = k then 1 else 0 := by
      rw [← integral_mFourier_mul, ← integral_const_mul]
      congr 1; funext x; simp; ring
    simp only [e, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq s j c]; simp [hj]
  · intro k _
    exact (by fun_prop : Continuous fun x : UnitAddTorus d => UnitAddTorus.mFourier (-j) x *
        (Complex.exp (-Complex.I * (((0:ℝ)*‖ξ k‖:ℝ):ℂ)) * c k * UnitAddTorus.mFourier k x)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem init_top_ne_top (c : (d → ℤ) → ℂ) :
    eLpNorm (wave ξ s c 0) ⊤ volume ≠ ⊤ :=
  (memLp_top_of_bound (wave_continuous ξ s c 0).aestronglyMeasurable _
    (Filter.Eventually.of_forall (wave_bound ξ s c 0))).eLpNorm_ne_top

theorem wave_eq_zero_of_init (c : (d → ℤ) → ℂ) (h : eLpNorm (wave ξ s c 0) ⊤ volume = 0)
    (t : ℝ) (x : UnitAddTorus d) : wave ξ s c t x = 0 := by
  have hae : wave ξ s c 0 =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (wave_continuous ξ s c 0).aestronglyMeasurable (by simp)).mp h
  have hc : ∀ j ∈ s, c j = 0 := by
    intro j hj
    rw [← coeff_wave_zero ξ s c j hj]
    exact integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx])
  unfold wave
  exact Finset.sum_eq_zero fun j hj => by simp [hc j hj]

/-- Normalization of the R2.H2 torus wave, with the zero branch. -/
theorem normalize (c : (d → ℤ) → ℂ) (p : ℝ) (hp : 2 ≤ p) :
    eLpNorm (fun q : ℝ × UnitAddTorus d => wave ξ s c q.1 q.2) (.ofReal p)
        ((volume.restrict (Icc (1:ℝ) 2)).prod volume) ^ p = 0 ∨
    ∃ (c' : (d → ℤ) → ℂ) (Z : ℝ), 0 < Z ∧
      eLpNorm (wave ξ s c' 0) ⊤ volume = 1 ∧
      eLpNorm (fun q : ℝ × UnitAddTorus d => wave ξ s c q.1 q.2) (.ofReal p)
          ((volume.restrict (Icc (1:ℝ) 2)).prod volume) ^ p =
        ENNReal.ofReal Z * eLpNorm (fun q : ℝ × UnitAddTorus d => wave ξ s c' q.1 q.2)
          (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume) ^ p ∧
      ENNReal.ofReal Z * (eLpNorm (wave ξ s c' 0) ⊤ volume ^ (p-2) *
          eLpNorm (wave ξ s c' 0) 2 volume ^ (2:ℝ)) =
        eLpNorm (wave ξ s c 0) ⊤ volume ^ (p-2) * eLpNorm (wave ξ s c 0) 2 volume ^ (2:ℝ) := by
  set N := eLpNorm (wave ξ s c 0) ⊤ volume with hN
  by_cases h0 : N = 0
  · left
    have hz : (fun q : ℝ × UnitAddTorus d => wave ξ s c q.1 q.2) = 0 := by
      funext q; exact wave_eq_zero_of_init ξ s c h0 q.1 q.2
    rw [hz, eLpNorm_zero]
    exact ENNReal.zero_rpow_of_pos (by linarith)
  right
  have hNt : N ≠ ⊤ := init_top_ne_top ξ s c
  set n := N.toReal with hn
  have hnpos : 0 < n := ENNReal.toReal_pos h0 hNt
  have hNn : N = ENNReal.ofReal n := (ENNReal.ofReal_toReal hNt).symm
  let c' : (d → ℤ) → ℂ := fun j => ((n⁻¹ : ℝ) : ℂ) * c j
  have hcc : c = fun j => ((n : ℝ) : ℂ) * c' j := by
    funext j; simp only [c', ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnpos.ne',
      Complex.ofReal_one, one_mul]
  have hW : wave ξ s c = fun t x => ((n : ℝ) : ℂ) * wave ξ s c' t x := by
    rw [hcc, wave_smul]
  have enorm_n : ‖((n : ℝ) : ℂ)‖ₑ = ENNReal.ofReal n := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnpos.le]
  have scale (r : ℝ≥0∞) (μ : Measure (UnitAddTorus d)) :
      eLpNorm (wave ξ s c 0) r μ = ENNReal.ofReal n * eLpNorm (wave ξ s c' 0) r μ := by
    have : wave ξ s c 0 = ((n : ℝ) : ℂ) • wave ξ s c' 0 := by
      rw [hW]; rfl
    rw [this, eLpNorm_const_smul, enorm_n]
  have hone : eLpNorm (wave ξ s c' 0) ⊤ volume = 1 := by
    have h := scale ⊤ volume
    rw [← hN, hNn] at h
    have hne : ENNReal.ofReal n ≠ 0 := by simpa using hnpos
    have := (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).mp (h.symm.trans (mul_one _).symm)
    exact this
  refine ⟨c', n ^ p, by positivity, hone, ?_, ?_⟩
  · have : (fun q : ℝ × UnitAddTorus d => wave ξ s c q.1 q.2) =
        ((n : ℝ) : ℂ) • (fun q : ℝ × UnitAddTorus d => wave ξ s c' q.1 q.2) := by
      rw [hW]; rfl
    rw [this, eLpNorm_const_smul, enorm_n, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.ofReal_rpow_of_pos hnpos]
  · rw [hNn, scale 2 volume, hone, ENNReal.one_rpow, one_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos hnpos,
      ENNReal.ofReal_rpow_of_pos hnpos]
    have hsplit : n ^ p = n ^ (p-2) * n ^ (2:ℝ) := by
      rw [← Real.rpow_add hnpos]; ring_nf
    rw [hsplit, ENNReal.ofReal_mul (by positivity)]
    ring

end OMA.WPCTorusNormalize

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1.H1 := by
  intro n s c
  have hp : (2:ℝ) ≤ 2*(((n:ℝ)+2)/(n+1)) := by
    rw [le_mul_iff_one_le_right (by norm_num), one_le_div (by positivity)]; linarith
  exact OMA.WPCTorusNormalize.normalize
    (fun (j : Fin (n+2) → ℤ) => (2*Real.pi/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) :
      OMA.S_wpc_local_smoothing_conjecture.Space (n+2))) s c _ hp
