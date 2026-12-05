import OMAStatements.S_mo_432331

open Matrix OMA.S_mo_432331 Matrix.SpecialLinearGroup

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

private def transform (A : ZMat) (U V : SL) : ZMat := (U : ZMat) * A * (V : ZMat)

private lemma composition_transform (A : ZMat) (U V E F : SL) :
    transform (transform A U V) E F = transform A (E * U) (V * F) := by
  simp only [transform, coe_mul, Matrix.mul_assoc]

private lemma det_transform (A : ZMat) (U V : SL) : (transform A U V).det = A.det := by
  simp [transform, det_mul]

private lemma transform_id (A : ZMat) : transform A 1 1 = A := by
  simp [transform]

private lemma common_left (d : ℤ) (A B : ZMat) (hA : ∀ i j, d ∣ A i j) :
    ∀ i j, d ∣ (A * B) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA i k) _

private lemma common_right (d : ℤ) (A B : ZMat) (hB : ∀ i j, d ∣ B i j) :
    ∀ i j, d ∣ (A * B) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hB k j) _

private lemma positive_corner (A : ZMat) (hA : A.det ≠ 0) :
    ∃ U V : SL, 0 < (transform A U V) 0 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    have hzero : A = 0 := by
      apply Matrix.ext
      intro i j
      exact h i j
    exact hA (by simp [hzero])
  let R : SL := ⟨!![0, 1; -1, 0], by norm_num [det_fin_two]⟩
  let S : SL := ⟨!![0, -1; 1, 0], by norm_num [det_fin_two]⟩
  let U : SL := if i = 0 then 1 else R
  let V : SL := if j = 0 then 1 else S
  have he : (transform A U V) 0 0 = A i j := by
    fin_cases i <;> fin_cases j <;>
      simp [transform, U, V, R, S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rcases lt_or_gt_of_ne hij with h | h
  · let W : SL := ⟨-(U : ZMat), by simp [det_neg]⟩
    refine ⟨W, V, ?_⟩
    change 0 < ((-(U : ZMat)) * A * (V : ZMat)) 0 0
    rw [neg_mul, neg_mul, Matrix.neg_apply]
    change 0 < -(transform A U V) 0 0
    rw [he]
    exact neg_pos.mpr h
  · exact ⟨U, V, he.symm ▸ h⟩

private def MinimalCorner (A : ZMat) (g : ℤ) : Prop :=
  ∀ U V : SL, 0 < (transform A U V) 0 0 → g ≤ (transform A U V) 0 0

private lemma minimal_transform {A : ZMat} {g : ℤ} (h : MinimalCorner A g) (U V : SL) :
    MinimalCorner (transform A U V) g := by
  intro E F hp
  rw [composition_transform] at hp ⊢
  exact h _ _ hp

private lemma divides_adjacent {D : ZMat} {g : ℤ} (hg : 0 < g) (h00 : D 0 0 = g)
    (hmin : MinimalCorner D g) : g ∣ D 0 1 ∧ g ∣ D 1 0 := by
  have remainder (b : ℤ) (U V : SL) (he : (transform D U V) 0 0 = b % g) : g ∣ b := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h0 := Int.emod_nonneg b (ne_of_gt hg)
    have hlt := Int.emod_lt_of_pos b hg
    by_contra! hs
    exact (not_le_of_gt hlt) (he ▸ hmin U V (he.symm ▸ lt_of_le_of_ne h0 hs.symm))
  constructor
  · let F : SL := ⟨!![-(D 0 1 / g), -1; 1, 0], by simp [det_fin_two]⟩
    apply remainder (D 0 1) 1 F
    simp [transform, F, Matrix.mul_apply, Fin.sum_univ_two, h00]
    linarith [Int.emod_add_ediv_mul (D 0 1) g]
  · let E : SL := ⟨!![-(D 1 0 / g), 1; -1, 0], by simp [det_fin_two]⟩
    apply remainder (D 1 0) E 1
    simp [transform, E, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00]
    linarith [Int.emod_add_ediv_mul (D 1 0) g]

private lemma diagonal_form (A : ZMat) (hA : A.det ≠ 0) :
    ∃ (U V : SL) (g z : ℤ), 0 < g ∧ g ∣ z ∧ transform A U V = !![g, 0; 0, z] := by
  classical
  let P (a : ℕ) := 0 < a ∧ ∃ U V : SL, (transform A U V) 0 0 = (a : ℤ)
  have hP : ∃ a, P a := by
    obtain ⟨U,V,hpos⟩ := positive_corner A hA
    exact ⟨((transform A U V) 0 0).toNat, (by omega),
      U, V, (Int.toNat_of_nonneg hpos.le).symm⟩
  let a := Nat.find hP
  obtain ⟨ha, U, V, h00⟩ := Nat.find_spec hP
  let D := transform A U V
  let g : ℤ := a
  have hg : 0 < g := by
    change (0 : ℤ) < (Nat.find hP : ℤ)
    exact_mod_cast ha
  have h00D : D 0 0 = g := h00
  have minA : MinimalCorner A g := by
    intro E F hp
    let b := (transform A E F) 0 0
    have hpb : P b.toNat := ⟨(by omega), E, F, (Int.toNat_of_nonneg hp.le).symm⟩
    have hnat := Nat.find_min' hP hpb
    have hint : (a : ℤ) ≤ (b.toNat : ℤ) := by exact_mod_cast hnat
    rwa [Int.toNat_of_nonneg hp.le] at hint
  have minD : MinimalCorner D g := minimal_transform minA U V
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := divides_adjacent hg h00D minD
  let E : SL := ⟨!![1, 0; -c, 1], by simp [det_fin_two]⟩
  let F : SL := ⟨!![1, -b; 0, 1], by simp [det_fin_two]⟩
  let z := D 1 1 - c * D 0 1
  have hd : transform D E F = !![g, 0; 0, z] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [transform, E, F, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, h00D, hb, hc, z] <;> ring
  have minDiag : MinimalCorner (!![g, 0; 0, z] : ZMat) g := hd ▸ minimal_transform minD E F
  let T : SL := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
  have hT : transform (!![g, 0; 0, z] : ZMat) T 1 = !![g, z; 0, z] := by
    simp [transform, T]
  have minT : MinimalCorner (!![g, z; 0, z] : ZMat) g := hT ▸ minimal_transform minDiag T 1
  have hz : g ∣ z := (divides_adjacent hg rfl minT).1
  exact ⟨E * U, V * F, g, z, hg, hz, (composition_transform A U V E F).symm.trans hd⟩

private lemma det_add_mixed (B C : ZMat) : (B + C).det = B.det + C.det + mixedDet B C := by
  simp only [det_fin_two, Matrix.add_apply, mixedDet]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_432331.main := by
  intro A m n hm hn hdet
  constructor
  · rintro ⟨B,C,rfl,hB,hC,hMix⟩ d hd
    have hb i j : d ∣ (B + C) i j := hd i j
    have hm2 : d ∣ (B + C) 0 0 * B 1 1 + B 0 0 * (B + C) 1 1 -
                  (B + C) 0 1 * B 1 0 - B 0 1 * (B + C) 1 0 :=
      dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left (hb 0 0) _)
        (dvd_mul_of_dvd_right (hb 1 1) _)) (dvd_mul_of_dvd_left (hb 0 1) _))
        (dvd_mul_of_dvd_right (hb 1 0) _)
    have he : (B + C) 0 0 * B 1 1 + B 0 0 * (B + C) 1 1 -
        (B + C) 0 1 * B 1 0 - B 0 1 * (B + C) 1 0 = 2 * B.det + mixedDet B C := by
      simp only [Matrix.add_apply, det_fin_two, mixedDet]
      ring
    rw [he, hB, hMix, add_zero] at hm2
    exact hm2
  · intro h
    have hA : A.det ≠ 0 := by omega
    obtain ⟨U,V,g,z,hg,hz,hd⟩ := diagonal_form A hA
    have hback (B : ZMat) : transform (transform B U V) U⁻¹ V⁻¹ = B := by
      rw [composition_transform, inv_mul_cancel, mul_inv_cancel, transform_id]
    have hgd : ∀ i j, g ∣ (!![g, 0; 0, z] : ZMat) i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hz]
    have hgA : ∀ i j, g ∣ A i j := by
      rw [← hback A, hd]
      exact common_left _ _ _ (common_right _ _ _ hgd)
    obtain ⟨w,hw⟩ := h g hgA
    let B₀ : ZMat := !![0, 1; -m, w]
    let C₀ : ZMat := !![g, -1; m, z-w]
    have hsum : B₀ + C₀ = transform A U V := by
      rw [hd]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [B₀, C₀]
    have hB : B₀.det = m := by simp [B₀, det_fin_two]
    have hC : C₀.det = n := by
      have hdProd : g*z = m+n := by
        have h' := congrArg Matrix.det hd
        rw [det_transform, ← hdet] at h'
        simpa [det_fin_two] using h'.symm
      simp [C₀, det_fin_two]
      linarith [mul_sub g z w]
    refine ⟨transform B₀ U⁻¹ V⁻¹, transform C₀ U⁻¹ V⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [← hback A, ← hsum]
      simp [transform, add_mul, mul_add]
    · rwa [det_transform]
    · rwa [det_transform]
    · have he := det_add_mixed (transform B₀ U⁻¹ V⁻¹) (transform C₀ U⁻¹ V⁻¹)
      have hs : transform B₀ U⁻¹ V⁻¹ + transform C₀ U⁻¹ V⁻¹ = A := by
        rw [← hback A, ← hsum]
        simp [transform, add_mul, mul_add]
      rw [hs, det_transform, det_transform, hB, hC] at he
      omega
