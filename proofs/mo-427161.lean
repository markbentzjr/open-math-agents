import OMAStatements.S_mo_427161
import Mathlib

open MeasureTheory OMA.S_mo_427161

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427161.main) := by
  intro h
  let q (j : ℕ) : ℝ := if j = 2 then 1 else 0
  obtain ⟨ρ, ⟨hρ, hnn, hint, h1⟩, hk⟩ := h 1 one_pos q (fun j => by dsimp [q]; split_ifs <;> norm_num) (hasSum_ite_eq 2 1)
  have hc0 (n : ℕ) : convPow q n 1 = 0 := by cases n <;> simp [convPow, q, Finset.Nat.antidiagonal_succ]
  have hI : ∫ x in Set.Ici (0 : ℝ), Real.exp (-x) * x * ρ x = 0 := by
    simpa [mixedPMF, compoundPMF, hc0] using hk 1
  rw [integral_Ici_eq_integral_Ioi] at hI h1
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hgint : Integrable (fun x => Real.exp (-x) * x * ρ x) μ :=
    (hint.mono_set Set.Ioi_subset_Ici_self).mono'
      (((Real.measurable_exp.comp measurable_neg).mul measurable_id).mul hρ).aestronglyMeasurable <|
      (ae_restrict_iff' measurableSet_Ioi).mpr <| .of_forall fun x (hx : 0 < x) => by
        have hρx := hnn x hx.le
        have hex : Real.exp (-x) * x ≤ 1 := by
          simpa [mul_comm] using (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.mpr (by norm_num))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le) hρx)]
        nlinarith
  have hgnn : 0 ≤ᵐ[μ] fun x => Real.exp (-x) * x * ρ x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr <| .of_forall fun x (hx : 0 < x) =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le) (hnn x hx.le)
  have hρ0 : ρ =ᵐ[μ] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hgnn hgint).mp hI, ae_restrict_mem measurableSet_Ioi] with x hx (hx0 : 0 < x)
    exact (mul_eq_zero.mp hx).resolve_left (mul_pos (Real.exp_pos _) hx0).ne'
  rw [integral_congr_ae hρ0] at h1; simp at h1
