import OMAStatements.S_mo_235737
import Mathlib

namespace M235737

open Matrix
open scoped ComplexOrder

/-- Quadratic-form computation behind Lemma S: an eigenvector of `Q - P` with a negative
eigenvalue witnesses that `Q * Q - P * P` is not positive semidefinite. -/
lemma quad_neg {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) (hQ : Q.PosSemidef)
    (x : Fin n → ℂ) (hx : x ≠ 0) (mu : ℝ) (hmu : mu < 0)
    (hD : (Q - P) *ᵥ x = (mu : ℂ) • x) : ¬ (Q * Q - P * P).PosSemidef := by
  intro h
  have hDh : (Q - P).IsHermitian := hQ.isHermitian.sub hP
  have h1 := h.dotProduct_mulVec_nonneg x
  have e : Q * Q - P * P = Q * (Q - P) + (Q - P) * Q - (Q - P) * (Q - P) := by noncomm_ring
  have hDs : star x ᵥ* (Q - P) = (mu : ℂ) • star x := by
    have := congrArg star hD
    rw [star_mulVec, hDh.eq] at this
    simpa using this
  have t1 : star x ⬝ᵥ ((Q * (Q - P)) *ᵥ x) = (mu : ℂ) * (star x ⬝ᵥ (Q *ᵥ x)) := by
    rw [← mulVec_mulVec, hD, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have t2 : star x ⬝ᵥ (((Q - P) * Q) *ᵥ x) = (mu : ℂ) * (star x ⬝ᵥ (Q *ᵥ x)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, hDs, smul_dotProduct, smul_eq_mul]
  have t3 : star x ⬝ᵥ (((Q - P) * (Q - P)) *ᵥ x) = (mu : ℂ) * ((mu : ℂ) * (star x ⬝ᵥ x)) := by
    rw [← mulVec_mulVec, hD, mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, hDs,
      smul_dotProduct, smul_eq_mul]
  rw [e, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, t1, t2, t3] at h1
  have hq := hQ.dotProduct_mulVec_nonneg x
  have hs : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
  rw [Complex.le_def] at h1 hq
  rw [Complex.lt_def] at hs
  have h1' := h1.1
  have hq' := hq.1
  have hs' := hs.1
  simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at h1' hq' hs'
  nlinarith [mul_nonneg (neg_nonneg.mpr hmu.le) hq', mul_pos (mul_pos_of_neg_of_neg hmu hmu) hs']

theorem lemmaS {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) (hQ : Q.PosSemidef)
    (h : (Q * Q - P * P).PosSemidef) : (Q - P).PosSemidef := by
  have hD : (Q - P).IsHermitian := hQ.isHermitian.sub hP
  rw [hD.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra hneg
  have hneg' : hD.eigenvalues i < 0 := by simpa using hneg
  refine quad_neg P Q hP hQ (⇑(hD.eigenvectorBasis i)) ?_ (hD.eigenvalues i) hneg' ?_ h
  · intro h0
    apply hD.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h0 j
  · rw [hD.mulVec_eigenvectorBasis]
    ext j
    simp

/-- `lam ^ 2 - S ^ 2` is positive semidefinite when `0 ≤ S ≤ lam`. -/
lemma sq_sub {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hSp : S.PosSemidef) (lam : ℝ) (hlam : 0 < lam)
    (hT0 : ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - S).PosSemidef) :
    (((lam : ℂ) * (lam : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - S * S).PosSemidef := by
  obtain ⟨T, hTdef⟩ : ∃ T, T = (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - S := ⟨_, rfl⟩
  have hT : T.PosSemidef := by rw [hTdef]; exact hT0
  have hc : (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = T + S := by rw [hTdef]; abel
  have hl : ∀ X : Matrix (Fin n) (Fin n) ℂ, (lam : ℂ) • X = (T + S) * X := by
    intro X
    rw [← hc, Matrix.smul_mul, Matrix.one_mul]
  have hcomm : T * S = S * T := by
    rw [hTdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  have hlam0 : (0 : ℂ) ≤ (lam : ℂ) := Complex.zero_le_real.mpr hlam.le
  have hinv : (0 : ℂ) ≤ (lam : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_pos.mpr hlam).le
  have h1 : (lam : ℂ) • (T * S) = S * T * Sᴴ + T * S * Tᴴ := by
    rw [hSp.isHermitian.eq, hT.isHermitian.eq]
    calc (lam : ℂ) • (T * S) = (T + S) * (T * S) := hl _
      _ = T * (T * S) + S * T * S := by noncomm_ring
      _ = T * (S * T) + S * T * S := by rw [hcomm]
      _ = S * T * S + T * S * T := by noncomm_ring
  have hTS : (T * S).PosSemidef := by
    have e : T * S = (lam : ℂ)⁻¹ • ((lam : ℂ) • (T * S)) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hlam.ne'), one_smul]
    rw [e, h1]
    exact ((hT.mul_mul_conjTranspose_same S).add (hSp.mul_mul_conjTranspose_same T)).smul hinv
  have e : ((lam : ℂ) * (lam : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - S * S
      = (lam : ℂ) • T + T * S := by
    calc ((lam : ℂ) * (lam : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - S * S
        = (T + S) * (T + S) - S * S := by
          rw [← hc, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      _ = (T + S) * T + T * S := by noncomm_ring
      _ = (lam : ℂ) • T + T * S := by rw [← hl]
  rw [e]
  exact (hT.smul hlam0).add hTS

/-- The key inequality with explicit two-sided inverses `Ai` of `A` and `Si` of `A + B`. -/
lemma key_aux {n : ℕ} (A B U Ai Si : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAi1 : A * Ai = 1) (hAi2 : Ai * A = 1) (hAih : Aiᴴ = Ai)
    (hS1 : (A + B) * Si = 1) (hS2 : Si * (A + B) = 1) (hSih : Siᴴ = Si)
    (hU1 : Uᴴ * U = 1) (hH : (A * U * B).IsHermitian)
    (lam : ℝ) (hlam : 0 < lam)
    (hS : ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + B)).PosSemidef) :
    ((lam : ℂ) • (A * Si * B) - A * U * B).PosSemidef ∧
    ((lam : ℂ) • (A * Si * B) + A * U * B).PosSemidef := by
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hBh : Bᴴ = B := hB.isHermitian.eq
  have hlam0 : (0 : ℂ) ≤ (lam : ℂ) := Complex.zero_le_real.mpr hlam.le
  -- W0 = A Si B = B Si A
  have hW : A * Si * B = B * Si * A := by
    have e1 : A * Si * B = B - B * Si * B := by
      calc A * Si * B = ((A + B) * Si) * B - B * Si * B := by noncomm_ring
        _ = B - B * Si * B := by rw [hS1, Matrix.one_mul]
    have e2 : B * Si * A = B - B * Si * B := by
      calc B * Si * A = B * (Si * (A + B)) - B * Si * B := by noncomm_ring
        _ = B - B * Si * B := by rw [hS2, Matrix.mul_one]
    rw [e1, e2]
  have hWp : (A * Si * B).PosSemidef := by
    have t : A * Si * B * Si * B = B * Si * A * Si * B := by rw [hW]
    have e : A * Si * B = (A * Si) * B * (A * Si)ᴴ + (B * Si) * A * (B * Si)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, hAh, hBh, hSih]
      calc A * Si * B = A * Si * B * (Si * (A + B)) := by rw [hS2, Matrix.mul_one]
        _ = A * Si * B * Si * A + A * Si * B * Si * B := by noncomm_ring
        _ = A * Si * B * Si * A + B * Si * A * Si * B := by rw [t]
        _ = (A * Si) * B * (Si * A) + (B * Si) * A * (Si * B) := by noncomm_ring
    rw [e]
    exact (hB.mul_mul_conjTranspose_same _).add (hA.mul_mul_conjTranspose_same _)
  -- F
  obtain ⟨F, hF1⟩ : ∃ F, F = Ai * B * Si := ⟨_, rfl⟩
  have hF0 : Ai * (A * Si * B) * Ai = F := by
    rw [hW, hF1]
    calc Ai * (B * Si * A) * Ai = Ai * B * Si * (A * Ai) := by simp only [Matrix.mul_assoc]
      _ = Ai * B * Si := by rw [hAi1, Matrix.mul_one]
  have hFp : F.PosSemidef := by
    rw [← hF0]
    have := hWp.mul_mul_conjTranspose_same Ai
    rwa [hAih] at this
  have hFh : Fᴴ = F := hFp.isHermitian.eq
  have hF2 : F = Si * B * Ai := by
    calc F = Fᴴ := hFh.symm
      _ = Si * B * Ai := by
        rw [hF1, conjTranspose_mul, conjTranspose_mul, hAih, hBh, hSih]
        simp only [Matrix.mul_assoc]
  have hQp : ((lam : ℂ) • F).PosSemidef := hFp.smul hlam0
  -- Y
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = Ai * (A * U * B) * Ai := ⟨_, rfl⟩
  have hYh : Y.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hYdef, conjTranspose_mul, conjTranspose_mul, hAih, hH.eq]
    simp only [Matrix.mul_assoc]
  have hY1 : Y = U * B * Ai := by
    calc Y = (Ai * A) * (U * B * Ai) := by rw [hYdef]; simp only [Matrix.mul_assoc]
      _ = U * B * Ai := by rw [hAi2, Matrix.one_mul]
  have hY2 : Y = Ai * B * Uᴴ := by
    calc Y = Yᴴ := hYh.eq.symm
      _ = Ai * B * Uᴴ := by
        rw [hY1, conjTranspose_mul, conjTranspose_mul, hAih, hBh]
        simp only [Matrix.mul_assoc]
  have hYY : Y * Y = Ai * B * B * Ai := by
    calc Y * Y = (Ai * B * Uᴴ) * (U * B * Ai) := by
          nth_rewrite 1 [hY2]
          rw [hY1]
      _ = Ai * B * (Uᴴ * U) * B * Ai := by simp only [Matrix.mul_assoc]
      _ = Ai * B * B * Ai := by rw [hU1, Matrix.mul_one]
  have hFS : F * ((A + B) * (A + B)) * F = Ai * B * B * Ai := by
    calc F * ((A + B) * (A + B)) * F
        = Ai * B * (Si * (A + B)) * ((A + B) * Si) * B * Ai := by
          nth_rewrite 1 [hF1]
          rw [hF2]
          simp only [Matrix.mul_assoc]
      _ = Ai * B * B * Ai := by rw [hS2, hS1, Matrix.mul_one, Matrix.mul_one]
  have hQQ : ((lam : ℂ) • F) * ((lam : ℂ) • F) - Y * Y
      = F * (((lam : ℂ) * (lam : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + B) * (A + B)) * Fᴴ := by
    rw [hFh, hYY, ← hFS, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  have hN := sq_sub (A + B) (hA.add hB) lam hlam hS
  have hQQp : (((lam : ℂ) • F) * ((lam : ℂ) • F) - Y * Y).PosSemidef := by
    rw [hQQ]
    exact hN.mul_mul_conjTranspose_same F
  have hQQp' : (((lam : ℂ) • F) * ((lam : ℂ) • F) - (-Y) * (-Y)).PosSemidef := by
    rw [neg_mul_neg]
    exact hQQp
  have r1 := lemmaS Y ((lam : ℂ) • F) hYh hQp hQQp
  have r2 := lemmaS (-Y) ((lam : ℂ) • F) hYh.neg hQp hQQp'
  have hAFA : A * F * A = A * Si * B := by
    rw [hW, hF1]
    calc A * (Ai * B * Si) * A = (A * Ai) * (B * Si * A) := by simp only [Matrix.mul_assoc]
      _ = B * Si * A := by rw [hAi1, Matrix.one_mul]
  have hAYA : A * Y * A = A * U * B := by
    rw [hYdef]
    calc A * (Ai * (A * U * B) * Ai) * A = (A * Ai) * (A * U * B) * (Ai * A) := by
          simp only [Matrix.mul_assoc]
      _ = A * U * B := by rw [hAi1, hAi2, Matrix.one_mul, Matrix.mul_one]
  constructor
  · have c := r1.mul_mul_conjTranspose_same A
    have e : A * ((lam : ℂ) • F - Y) * Aᴴ = (lam : ℂ) • (A * Si * B) - A * U * B := by
      rw [hAh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAFA, hAYA]
    rwa [e] at c
  · have c := r2.mul_mul_conjTranspose_same A
    have e : A * ((lam : ℂ) • F - -Y) * Aᴴ = (lam : ℂ) • (A * Si * B) + A * U * B := by
      rw [hAh, sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hAFA, hAYA]
    rwa [e] at c

theorem key {n : ℕ} (A B U : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hH : (A * U * B).IsHermitian)
    (lam : ℝ) (hlam : 0 < lam)
    (hS : ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + B)).PosSemidef) :
    ((lam : ℂ) • (A * (A + B)⁻¹ * B) - A * U * B).PosSemidef ∧
    ((lam : ℂ) • (A * (A + B)⁻¹ * B) + A * U * B).PosSemidef := by
  have hSd : (A + B).PosDef := hA.add hB
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hSdet : IsUnit (A + B).det := (Matrix.isUnit_iff_isUnit_det (A + B)).mp hSd.isUnit
  exact key_aux A B U A⁻¹ (A + B)⁻¹ hA.posSemidef hB.posSemidef
    (Matrix.mul_nonsing_inv A hAdet) (Matrix.nonsing_inv_mul A hAdet) hA.inv.isHermitian.eq
    (Matrix.mul_nonsing_inv (A + B) hSdet) (Matrix.nonsing_inv_mul (A + B) hSdet)
    hSd.inv.isHermitian.eq hU1 hH lam hlam hS


theorem nnnorm_ofReal_le {x lam : ℝ} (h0 : 0 ≤ x) (hx : x ≤ lam) :
    ((‖(x : ℂ)‖₊ : NNReal) : ENNReal) ≤ ENNReal.ofReal lam := by
  have h1 : ‖(x : ℂ)‖₊ = Real.toNNReal x := by
    apply NNReal.eq
    simp [abs_of_nonneg h0, Real.coe_toNNReal x h0]
  rw [h1]
  exact ENNReal.ofReal_le_ofReal hx

theorem ofReal_le_nnnorm {x : ℝ} (h0 : 0 ≤ x) :
    ENNReal.ofReal x ≤ ((‖(x : ℂ)‖₊ : NNReal) : ENNReal) := by
  have h1 : ‖(x : ℂ)‖₊ = Real.toNNReal x := by
    apply NNReal.eq
    simp [abs_of_nonneg h0, Real.coe_toNNReal x h0]
  rw [h1]
  exact le_rfl

theorem spec_sub {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (c z : ℂ)
    (hz : z ∈ spectrum ℂ (c • (1 : Matrix (Fin n) (Fin n) ℂ) - N)) :
    ∃ a ∈ ({c} : Set ℂ), ∃ b ∈ spectrum ℂ N, a - b = z := by
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hz
  exact hz

theorem glue_upper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) (lam : ℝ)
    (h : ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).PosSemidef) :
    spectralRadius ℂ M ≤ ENNReal.ofReal lam := by
  unfold spectralRadius
  refine iSup₂_le fun mu hmu => ?_
  have h2 : (lam : ℂ) - mu ∈ spectrum ℂ ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq]
    exact Set.sub_mem_sub rfl hmu
  have h1 := hmu
  rw [hM.1.spectrum_eq_image_range] at h1
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := h1
  rw [h.1.spectrum_eq_image_range] at h2
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h2
  have hj' := congrArg Complex.re hj
  simp at hj'
  have hi0 := hM.eigenvalues_nonneg i
  have hj0 := h.eigenvalues_nonneg j
  exact nnnorm_ofReal_le (x := hM.1.eigenvalues i) hi0 (by linarith)

theorem glue_lower {n : ℕ} (hn : 0 < n) (N : Matrix (Fin n) (Fin n) ℂ) (hN : N.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - N).PosSemidef ∧
      ENNReal.ofReal lam ≤ spectralRadius ℂ N := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hN.1.eigenvalues
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨hN.1.eigenvalues i, hN.eigenvalues_pos i, ?_, ?_⟩
  · have hH : (((hN.1.eigenvalues i : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - N).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hN.1.eq]
      simp
    rw [hH.posSemidef_iff_eigenvalues_nonneg]
    intro j
    have hmem : ((hH.eigenvalues j : ℝ) : ℂ) ∈
        spectrum ℂ (((hN.1.eigenvalues i : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - N) := by
      rw [hH.spectrum_eq_image_range]
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := spec_sub N _ _ hmem
    rw [hN.1.spectrum_eq_image_range] at hb
    obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hb
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have hre := congrArg Complex.re hab
    simp at hre
    have hk := hi k (Finset.mem_univ _)
    simp only [Pi.zero_apply]
    linarith
  · have hmem : ((hN.1.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ N := by
      rw [hN.1.spectrum_eq_image_range]
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
    refine le_trans (ofReal_le_nnnorm (hN.eigenvalues_pos i).le) ?_
    unfold spectralRadius
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ N) => ((‖k‖₊ : NNReal) : ENNReal))
      _ hmem

theorem glue_combined {n : ℕ} (hn : 0 < n) (M N : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef)
    (hN : N.PosDef)
    (hstep : ∀ lam : ℝ, 0 < lam → ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - N).PosSemidef →
      ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).PosSemidef) :
    spectralRadius ℂ M ≤ spectralRadius ℂ N := by
  obtain ⟨lam, hpos, hpsd, hle⟩ := glue_lower hn N hN
  exact le_trans (glue_upper M hM lam (hstep lam hpos hpsd)) hle

section Fin

variable {n : ℕ}

/-- lam (lam S - S^2) = S P S + P S P with P = lam - S. -/
lemma id6 (S : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    c • (c • S - S * S) = S * (c • (1 : Matrix (Fin n) (Fin n) ℂ) - S) * S
      + (c • (1 : Matrix (Fin n) (Fin n) ℂ) - S) * S * (c • (1 : Matrix (Fin n) (Fin n) ℂ) - S) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, smul_sub]
  module

lemma ra_id (X S Si : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (h1 : S * Si = 1) (h2 : Si * S = 1) :
    X * Si * (c • S - S * S) * (Si * X) = c • X - X * X - c • (X * Si * (S - X)) := by
  have e1 : Si * (c • S - S * S) * Si = c • Si - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, h1]
  have e2 : X * Si * (S - X) = X - X * Si * X := by
    rw [Matrix.mul_sub, Matrix.mul_assoc X Si S, h2, Matrix.mul_one]
  have e3 : X * Si * (c • S - S * S) * (Si * X) = X * (Si * (c • S - S * S) * Si) * X := by
    simp only [Matrix.mul_assoc]
  rw [e3, e1, e2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    smul_sub]
  abel

lemma w_symm (X S Si : Matrix (Fin n) (Fin n) ℂ) (h1 : S * Si = 1) (h2 : Si * S = 1) :
    X * Si * (S - X) = (S - X) * Si * X := by
  rw [Matrix.mul_sub, Matrix.mul_assoc X Si S, h2, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
    h1, Matrix.one_mul]

lemma id7 (A B U Uh W : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hUU : U * Uh = 1)
    (hH : B * Uh * A = A * U * B) :
    c • (Uh * A * U + B) - (Uh * A * U + B) * (Uh * A * U + B)
      = Uh * (c • A - A * A - W) * U + (c • B - B * B - W)
        + (1 / 2 : ℂ) • ((Uh - 1) * (W + A * U * B) * (U - 1)
          + (Uh + 1) * (W - A * U * B) * (U + 1)) := by
  have hDD : (Uh * A * U) * (Uh * A * U) = Uh * (A * A) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uh, hUU, Matrix.one_mul]
  have hDB : (Uh * A * U) * B + B * (Uh * A * U) = Uh * (A * U * B) + (A * U * B) * U := by
    have a1 : B * (Uh * A * U) = A * U * B * U := by
      rw [← hH]
      simp only [Matrix.mul_assoc]
    have a2 : Uh * A * U * B = Uh * (A * U * B) := by
      simp only [Matrix.mul_assoc]
    rw [a1, a2]
  have e0 : c • (Uh * A * U + B) - (Uh * A * U + B) * (Uh * A * U + B)
      = c • (Uh * A * U) + c • B - (Uh * A * U) * (Uh * A * U)
        - ((Uh * A * U) * B + B * (Uh * A * U)) - B * B := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  rw [e0, hDD, hDB]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  module

lemma id8 (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    c • (c • (1 : Matrix (Fin n) (Fin n) ℂ) - M) = (c • M - M * M)
      + (c • (1 : Matrix (Fin n) (Fin n) ℂ) - M) * (c • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, smul_sub]
  module

lemma psd_of_smul (X : Matrix (Fin n) (Fin n) ℂ) (lam : ℝ) (hlam : 0 < lam)
    (h : ((lam : ℂ) • X).PosSemidef) : X.PosSemidef := by
  have hc : (0 : ℂ) ≤ ((lam⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (inv_pos.mpr hlam).le
  have h2 := h.smul hc
  have hne : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have e : ((lam⁻¹ : ℝ) : ℂ) • ((lam : ℂ) • X) = X := by
    rw [smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hne, one_smul]
  rwa [e] at h2

theorem finish {n : ℕ} (A B U : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hH : (A * U * B).IsHermitian)
    (lam : ℝ) (hlam : 0 < lam)
    (hS : ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + B)).PosSemidef)
    (hm : ((lam : ℂ) • (A * (A + B)⁻¹ * B) - A * U * B).PosSemidef)
    (hp : ((lam : ℂ) • (A * (A + B)⁻¹ * B) + A * U * B).PosSemidef) :
    ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Uᴴ * A * U + B)).PosSemidef := by
  have hSpd : (A + B).PosDef := hA.add hB
  have hSh : (A + B)ᴴ = A + B := hSpd.isHermitian.eq
  have hdet : IsUnit (A + B).det := (Matrix.isUnit_iff_isUnit_det _).mp hSpd.isUnit
  have h1 : (A + B) * (A + B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : (A + B)⁻¹ * (A + B) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hSih : ((A + B)⁻¹)ᴴ = (A + B)⁻¹ := hSpd.inv.isHermitian.eq
  -- step 6
  have hT : ((lam : ℂ) • (A + B) - (A + B) * (A + B)).PosSemidef := by
    apply psd_of_smul _ lam hlam
    rw [id6]
    have t1 := hS.conjTranspose_mul_mul_same (A + B)
    rw [hSh] at t1
    have t2 := hSpd.posSemidef.conjTranspose_mul_mul_same
      ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + B))
    rw [hS.isHermitian.eq] at t2
    exact t1.add t2
  have hRa : ((lam : ℂ) • A - A * A - (lam : ℂ) • (A * (A + B)⁻¹ * B)).PosSemidef := by
    have t := hT.conjTranspose_mul_mul_same ((A + B)⁻¹ * A)
    rw [conjTranspose_mul, hSih, hA.isHermitian.eq, ra_id A (A + B) _ _ h1 h2,
      add_sub_cancel_left] at t
    exact t
  have hRb : ((lam : ℂ) • B - B * B - (lam : ℂ) • (A * (A + B)⁻¹ * B)).PosSemidef := by
    have t := hT.conjTranspose_mul_mul_same ((A + B)⁻¹ * B)
    have ws := w_symm A (A + B) _ h1 h2
    rw [add_sub_cancel_left] at ws
    rw [conjTranspose_mul, hSih, hB.isHermitian.eq, ra_id B (A + B) _ _ h1 h2,
      add_sub_cancel_right, ← ws] at t
    exact t
  -- step 7
  have hH' : B * Uᴴ * A = A * U * B := by
    have := hH.eq
    rw [conjTranspose_mul, conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq,
      ← Matrix.mul_assoc] at this
    exact this
  have hMM : ((lam : ℂ) • (Uᴴ * A * U + B) - (Uᴴ * A * U + B) * (Uᴴ * A * U + B)).PosSemidef := by
    rw [id7 A B U Uᴴ ((lam : ℂ) • (A * (A + B)⁻¹ * B)) _ hU2 hH']
    have t1 := hRa.conjTranspose_mul_mul_same U
    have t2 := hp.conjTranspose_mul_mul_same (U - 1)
    have t3 := hm.conjTranspose_mul_mul_same (U + 1)
    rw [conjTranspose_sub, conjTranspose_one] at t2
    rw [conjTranspose_add, conjTranspose_one] at t3
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      have h : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
      simpa using h
    exact (t1.add hRb).add ((t2.add t3).smul hhalf)
  -- step 8
  have hMh : (Uᴴ * A * U + B)ᴴ = Uᴴ * A * U + B :=
    ((hA.posSemidef.conjTranspose_mul_mul_same U).add hB.posSemidef).isHermitian.eq
  have hNh : ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Uᴴ * A * U + B))ᴴ
      = (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Uᴴ * A * U + B) := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hMh]
    simp
  apply psd_of_smul _ lam hlam
  rw [id8]
  have t := posSemidef_conjTranspose_mul_self
    ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Uᴴ * A * U + B))
  rw [hNh] at t
  exact hMM.add t

end Fin

end M235737

open Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_235737.main := by
  intro n hn A B U hA hB hU1 hU2 hH
  refine M235737.glue_combined hn _ _
    ((hA.posSemidef.conjTranspose_mul_mul_same U).add hB.posSemidef) (hA.add hB) ?_
  intro lam hlam hS
  have hk := M235737.key A B U hA hB hU1 hU2 hH lam hlam hS
  exact M235737.finish A B U hA hB hU1 hU2 hH lam hlam hS hk.1 hk.2
