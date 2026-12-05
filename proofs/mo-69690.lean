import OMAStatements.S_mo_69690
import Mathlib

open MeasureTheory ProbabilityTheory Real


namespace ZetaAux

abbrev Par : Type := {v : NNReal // v ≠ 0}

noncomputable def pm (θ : Par) (x : Fin 2) (y : ℝ) : ℝ :=
  (1 / 2) * gaussianPDFReal ((x : ℕ) : ℝ) θ.1 y

def t0 : Par := ⟨1, one_ne_zero⟩

noncomputable def q916 : NNReal := ⟨9 / 16, by norm_num⟩

lemma q916_coe : (q916 : ℝ) = 9 / 16 := rfl

noncomputable def t1 : Par := ⟨q916, by
  intro h
  have := congrArg (fun v : NNReal => (v : ℝ)) h
  simp only [q916_coe, NNReal.coe_zero] at this
  norm_num at this⟩

lemma t1_val : ((t1.1 : NNReal) : ℝ) = 9 / 16 := rfl

lemma t0_val : ((t0.1 : NNReal) : ℝ) = 1 := rfl

lemma model : OMA.S_mo_69690.IsLatentModel (MeasureTheory.volume : Measure ℝ) pm := by
  refine ⟨fun θ x y => ?_, fun θ x => ?_, fun θ => ?_⟩
  · unfold pm
    have := gaussianPDFReal_nonneg ((x : ℕ) : ℝ) θ.1 y
    positivity
  · exact (integrable_gaussianPDFReal _ _).const_mul _
  · simp only [pm, Fin.sum_univ_two, integral_const_mul,
      integral_gaussianPDFReal_eq_one _ θ.2]
    norm_num

lemma S_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)

lemma v00 : pm t0 0 (-3/4) = (1/2) * (√(2 * π))⁻¹ * rexp (-(9/32)) := by
  simp only [pm, gaussianPDFReal]
  rw [t0_val]
  norm_num
  ring_nf

lemma v01 : pm t0 1 (-3/4) = (1/2) * (√(2 * π))⁻¹ * rexp (-(49/32)) := by
  simp only [pm, gaussianPDFReal]
  rw [t0_val]
  norm_num
  ring_nf

lemma sq916 : √(2 * π * (9/16)) = √(2 * π) * (3/4) := by
  rw [Real.sqrt_mul (by positivity)]
  congr 1
  rw [show (9/16 : ℝ) = (3/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma v10 : pm t1 0 (-3/4) = (1/2) * (√(2 * π))⁻¹ * ((4/3) * rexp (-(1/2))) := by
  simp only [pm, gaussianPDFReal]
  rw [t1_val, sq916]
  norm_num
  field_simp

lemma v11 : pm t1 1 (-3/4) = (1/2) * (√(2 * π))⁻¹ * ((4/3) * rexp (-(49/18))) := by
  simp only [pm, gaussianPDFReal]
  rw [t1_val, sq916]
  norm_num
  field_simp

lemma exp_lower (a : ℝ) (n : ℕ) (hn : 0 < n) (h : a / n ≤ 1) :
    (1 - a / n) ^ n ≤ rexp (-a) := by
  have h1 : rexp (-a) = rexp (-(a / n)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [h1]
  apply pow_le_pow_left₀ (by linarith)
  have := Real.add_one_le_exp (-(a / n))
  linarith

lemma exp_upper (a : ℝ) (n : ℕ) (hn : 0 < n) (ha : 0 ≤ a) :
    rexp (-a) ≤ 1 / (1 + a / n) ^ n := by
  have h1 : rexp a = rexp (a / n) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h2 : (1 + a / n) ^ n ≤ rexp a := by
    rw [h1]
    apply pow_le_pow_left₀ (by positivity)
    have := Real.add_one_le_exp (a / n)
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h2

lemma numeric : (4/3) * (rexp (-(1/2)) + rexp (-(49/18))) <
    rexp (-(9/32)) + rexp (-(49/32)) := by
  have a1 := exp_lower (9/32) 8 (by norm_num) (by norm_num)
  have a2 := exp_lower (49/32) 16 (by norm_num) (by norm_num)
  have b1 := exp_upper (1/2) 8 (by norm_num) (by norm_num)
  have b2 := exp_upper (49/18) 16 (by norm_num) (by norm_num)
  norm_num at a1 a2 b1 b2
  linarith

lemma estep : ∀ x : Fin 2, pm t0 x (-3/4) ≤ pm t0 0 (-3/4) := by
  intro x
  fin_cases x
  · exact le_refl _
  · show pm t0 1 (-3/4) ≤ pm t0 0 (-3/4)
    rw [v00, v01]
    have := S_pos
    have h : rexp (-(49/32)) ≤ rexp (-(9/32)) := Real.exp_le_exp.mpr (by norm_num)
    have : 0 < (1/2) * (√(2 * π))⁻¹ := by positivity
    nlinarith

lemma key (u : ℝ) (_hu : 0 < u) : u * rexp (-(u ^ 2 / 2)) ≤ rexp (-(1/2)) := by
  have h1 : u ≤ rexp ((u ^ 2 - 1) / 2) := by
    have := Real.add_one_le_exp ((u ^ 2 - 1) / 2)
    nlinarith [sq_nonneg (u - 1)]
  have h2 : rexp ((u ^ 2 - 1) / 2) * rexp (-(u ^ 2 / 2)) = rexp (-(1/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc u * rexp (-(u ^ 2 / 2)) ≤ rexp ((u ^ 2 - 1) / 2) * rexp (-(u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = rexp (-(1/2)) := h2

lemma mstep : ∀ η : Par, pm η 0 (-3/4) ≤ pm t1 0 (-3/4) := by
  intro η
  rw [v10]
  have hv : (0 : ℝ) < η.1 := by
    have := η.2
    exact lt_of_le_of_ne η.1.2 (fun h => this (NNReal.coe_eq_zero.mp h.symm))
  set v : ℝ := (η.1 : ℝ) with hvdef
  set w : ℝ := √v with hw
  have hwpos : 0 < w := Real.sqrt_pos.mpr hv
  have hvw : v = w ^ 2 := by rw [hw, Real.sq_sqrt hv.le]
  have hsq : √(2 * π * v) = √(2 * π) * w := by
    rw [Real.sqrt_mul (by positivity)]
  have hval : pm η 0 (-3/4) = (1/2) * (√(2 * π))⁻¹ * (w⁻¹ * rexp (-(9/16) / (2 * w ^ 2))) := by
    simp only [pm, gaussianPDFReal]
    rw [← hvdef, hsq, ← hvw]
    norm_num
    ring_nf
  rw [hval]
  have hS := S_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set u : ℝ := 3 / (4 * w) with hu
  have hupos : 0 < u := by positivity
  have hk := key u hupos
  have e1 : w⁻¹ = (4/3) * u := by
    rw [hu]
    field_simp
  have e2 : -(9/16) / (2 * w ^ 2) = -(u ^ 2 / 2) := by
    rw [hu]
    field_simp
    ring
  rw [e1, e2]
  nlinarith

lemma disproof_aux : ¬ (∀ (Θ L Ω : Type) [Fintype L] [MeasurableSpace Ω] (ν : Measure Ω)
    (p : Θ → L → Ω → ℝ), OMA.S_mo_69690.IsLatentModel ν p →
    ∀ (y : Ω) (θ : Θ) (x' : L) (θ' : Θ), OMA.S_mo_69690.IsHardEMStep p y θ x' θ' →
      OMA.S_mo_69690.likelihood p θ y ≤ OMA.S_mo_69690.likelihood p θ' y) := by
  intro h
  have := h Par (Fin 2) ℝ MeasureTheory.volume pm model (-3/4) t0 0 t1 ⟨estep, mstep⟩
  simp only [OMA.S_mo_69690.likelihood, Fin.sum_univ_two] at this
  rw [v00, v01, v10, v11] at this
  have hS := S_pos
  have hn := numeric
  have hc : 0 < (1/2) * (√(2 * π))⁻¹ := by positivity
  nlinarith

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69690.main) := ZetaAux.disproof_aux
