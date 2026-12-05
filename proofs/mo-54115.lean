import OMAStatements.S_mo_54115
import Mathlib

-- Problem mo-54115: not even for discrete valuation rings. With C = ℝ⟦X⟧ and A = B = ℂ⟦X⟧,
-- the element e = (1 - i ⊗ i) / 2 of A ⊗_C B is idempotent; multiplication sends it to 1 and
-- the map a ⊗ b ↦ a * conj(b) sends it to 0, so e is neither 0 nor 1 and A ⊗_C B is not local.

open OMA.S_mo_54115
open PowerSeries TensorProduct

namespace OMA.P_mo_54115

noncomputable abbrev R := PowerSeries ℝ
noncomputable abbrev S := PowerSeries ℂ

noncomputable instance algRS : Algebra R S := (PowerSeries.map Complex.ofRealHom).toAlgebra

lemma algebraMap_eq : algebraMap R S = PowerSeries.map Complex.ofRealHom := rfl

lemma isLocalHom_RS : IsLocalHom (algebraMap R S) := by
  constructor
  intro a ha
  rw [PowerSeries.isUnit_iff_constantCoeff] at ha ⊢
  rw [algebraMap_eq] at ha
  have hc : constantCoeff (PowerSeries.map Complex.ofRealHom a) =
      Complex.ofRealHom (constantCoeff a) := MvPowerSeries.constantCoeff_map _ _
  rw [hc] at ha
  have h0 : Complex.ofRealHom (constantCoeff a) ≠ 0 := ha.ne_zero
  have : constantCoeff a ≠ 0 := by
    intro e; apply h0; rw [e]; simp
  exact this.isUnit

/-- Complex conjugation on coefficients, as an `R`-algebra map. -/
noncomputable def conjS : S →ₐ[R] S :=
  { PowerSeries.map (starRingEnd ℂ) with
    commutes' := by
      intro r
      show PowerSeries.map (starRingEnd ℂ) (algebraMap R S r) = algebraMap R S r
      rw [algebraMap_eq, ← RingHom.comp_apply, ← PowerSeries.map_comp]
      congr 2
      ext x
      simp }

lemma conjS_apply (f : S) : conjS f = PowerSeries.map (starRingEnd ℂ) f := rfl

noncomputable def I : S := PowerSeries.C Complex.I
noncomputable def H : S := PowerSeries.C (1 / 2 : ℂ)

lemma I_mul_I : I * I = -1 := by
  unfold I
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

lemma conj_I : conjS I = -I := by
  rw [conjS_apply]
  unfold I
  rw [PowerSeries.map_C, Complex.conj_I, map_neg]

lemma H_two : H * 2 = 1 := by
  unfold H
  have : (2 : S) = PowerSeries.C (2 : ℂ) := (map_ofNat PowerSeries.C 2).symm
  rw [this, ← map_mul]
  norm_num

noncomputable def e : TensorProduct R S S := (H ⊗ₜ[R] (1 : S)) * (1 - I ⊗ₜ[R] I)

lemma tt : (I ⊗ₜ[R] I) * (I ⊗ₜ[R] I) = (1 : TensorProduct R S S) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, I_mul_I, neg_tmul, tmul_neg, neg_neg]
  exact Algebra.TensorProduct.one_def.symm

lemma hh : (H ⊗ₜ[R] (1 : S)) * (H ⊗ₜ[R] (1 : S)) * 2 = (H ⊗ₜ[R] (1 : S)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have h2 : (2 : TensorProduct R S S) = (2 : S) ⊗ₜ[R] (1 : S) := by
    rw [show (2 : TensorProduct R S S) = 1 + 1 from one_add_one_eq_two.symm,
      Algebra.TensorProduct.one_def, ← add_tmul, one_add_one_eq_two]
  rw [h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc, H_two, mul_one]

lemma e_idem : e * e = e := by
  unfold e
  have : (1 - I ⊗ₜ[R] I) * (1 - I ⊗ₜ[R] I) = (2 : TensorProduct R S S) * (1 - I ⊗ₜ[R] I) := by
    have := tt
    linear_combination this
  calc (H ⊗ₜ[R] (1 : S)) * (1 - I ⊗ₜ[R] I) * ((H ⊗ₜ[R] (1 : S)) * (1 - I ⊗ₜ[R] I))
      = (H ⊗ₜ[R] (1 : S)) * (H ⊗ₜ[R] (1 : S)) * ((1 - I ⊗ₜ[R] I) * (1 - I ⊗ₜ[R] I)) := by ring
    _ = (H ⊗ₜ[R] (1 : S)) * (H ⊗ₜ[R] (1 : S)) * 2 * (1 - I ⊗ₜ[R] I) := by rw [this]; ring
    _ = (H ⊗ₜ[R] (1 : S)) * (1 - I ⊗ₜ[R] I) := by rw [hh]

noncomputable def mulMap : TensorProduct R S S →ₐ[R] S := Algebra.TensorProduct.lmul' R

noncomputable def conjMap : TensorProduct R S S →ₐ[R] S :=
  Algebra.TensorProduct.productMap (AlgHom.id R S) conjS

lemma mul_e : mulMap e = 1 := by
  unfold e mulMap
  rw [map_mul, map_sub, map_one, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, I_mul_I, sub_neg_eq_add]
  rw [show (1 : S) + 1 = 2 by norm_num, H_two]

lemma conj_e : conjMap e = 0 := by
  unfold e conjMap
  rw [map_mul, map_sub, map_one, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, conj_I]
  simp only [AlgHom.id_apply, map_one, mul_one, mul_neg, I_mul_I, neg_neg, sub_self, mul_zero]

end OMA.P_mo_54115

open OMA.P_mo_54115 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54115.main) := by
  intro h
  have hloc := h R S S isLocalHom_RS isLocalHom_RS
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · have h1 : e = 1 := hu.mul_left_cancel (by rw [mul_one]; exact e_idem)
    have := mul_e
    have h2 := conj_e
    rw [h1, map_one] at h2
    exact one_ne_zero h2
  · have h0 : 1 - e = 1 := by
      have hid : (1 - e) * (1 - e) = 1 - e := by
        have := e_idem
        linear_combination this
      exact hu.mul_left_cancel (by rw [mul_one]; exact hid)
    have he : e = 0 := by linear_combination -h0
    have := mul_e
    rw [he, map_zero] at this
    exact zero_ne_one this
