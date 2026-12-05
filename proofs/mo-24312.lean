import OMAStatements.S_mo_24312
import Mathlib

open OMA.S_mo_24312

abbrev mo24312_PS := MvPowerSeries (Fin 1) (ZMod 4)

noncomputable def mo24312_e1 : Fin 1 →₀ ℕ := Finsupp.single 0 1

theorem mo24312_coeff1_mul (f g : mo24312_PS) :
    MvPowerSeries.coeff mo24312_e1 (f * g) =
      MvPowerSeries.coeff 0 f * MvPowerSeries.coeff mo24312_e1 g +
      MvPowerSeries.coeff mo24312_e1 f * MvPowerSeries.coeff 0 g := by
  classical
  rw [MvPowerSeries.coeff_mul, mo24312_e1, Finsupp.antidiagonal_single]
  rw [show (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {((0 : ℕ), (1 : ℕ)), (1, 0)} from rfl]
  simp

noncomputable def mo24312_eps (f : mo24312_PS) : ZMod 4 :=
  MvPowerSeries.constantCoeff f + 2 * MvPowerSeries.coeff mo24312_e1 f

noncomputable def mo24312_h : mo24312_PS →ₐ[ZMod 4] mo24312_PS where
  toFun f := MvPowerSeries.C (mo24312_eps f)
  map_one' := by simp [mo24312_eps, mo24312_e1, MvPowerSeries.coeff_one]
  map_mul' f g := by
    rw [← map_mul]
    congr 1
    unfold mo24312_eps
    rw [mo24312_coeff1_mul, map_mul]
    have h4 : (4 : ZMod 4) = 0 := rfl
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    linear_combination (-MvPowerSeries.coeff mo24312_e1 f * MvPowerSeries.coeff mo24312_e1 g) * h4
  map_zero' := by simp [mo24312_eps]
  map_add' f g := by
    rw [← map_add]; congr 1; unfold mo24312_eps; simp only [map_add]; ring
  commutes' r := by
    show MvPowerSeries.C (mo24312_eps (MvPowerSeries.C r)) = MvPowerSeries.C r
    congr 1
    simp [mo24312_eps, mo24312_e1, MvPowerSeries.coeff_C]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24312.main) := by
  intro H
  have hc : AdicContinuous (m := 1) (n := 1) mo24312_h := by
    intro k
    refine ⟨2, fun f hf => ?_⟩
    have h0 : MvPowerSeries.coeff 0 f = 0 := hf 0 (by simp)
    have h1 : MvPowerSeries.coeff mo24312_e1 f = 0 := hf _ (by simp [mo24312_e1])
    have : mo24312_h f = 0 := by
      show MvPowerSeries.C (mo24312_eps f) = 0
      rw [mo24312_eps, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, h1]; simp
    rw [this]; intro d _; simp
  have := H (ZMod 4) 1 1 mo24312_h hc 0
  revert this
  show MvPowerSeries.constantCoeff (MvPowerSeries.C (mo24312_eps (MvPowerSeries.X 0))) ≠ 0
  simp [mo24312_eps, mo24312_e1, MvPowerSeries.coeff_X]
  decide
