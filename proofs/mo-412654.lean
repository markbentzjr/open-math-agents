import OMAStatements.S_mo_412654
import Mathlib

open OMA.S_mo_412654

private lemma tailNorm_eq_zero_of_finrank_range_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (h : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ k) :
    tailNorm k A = 0 := by
  unfold tailNorm
  rw [Finset.sum_eq_zero]
  · simp
  · intro i hi
    have hik : k ≤ i := (Finset.mem_Ico.mp hi).1
    have hzero : (Matrix.toEuclideanLin A).singularValues i = 0 :=
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr (h.trans hik)
    simp [hzero]

private lemma finrank_range_toEuclideanLin_le_min {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ min m n := by
  apply le_min
  · calc Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.finrank_le _
      _ = m := by simp
  · calc Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.finrank_range_le _
      _ = n := by simp

private lemma toEuclideanLin_single {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (i : Fin m) :
    (Matrix.toEuclideanLin M (PiLp.single 2 j (1 : ℝ))).ofLp i = M i j := by
  change (M.mulVec (PiLp.single 2 j (1 : ℝ)).ofLp) i = M i j
  simp [Matrix.mulVec, dotProduct]

theorem OMA.solution : type_of% @OMA.S_mo_412654.main := by
  intro m n k hk
  constructor
  · intro hconv
    by_contra hlt
    push Not at hlt
    have hkm : k < m := lt_of_lt_of_le hlt (min_le_left m n)
    have hkn : k < n := lt_of_lt_of_le hlt (min_le_right m n)
    let A : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j => if i.val = j.val ∧ i.val < k then (1 : ℝ) else 0
    let B : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j => if i.val = j.val ∧ i.val = k then (1 : ℝ) else 0
    let eA : Fin k → EuclideanSpace ℝ (Fin m) :=
      fun r => PiLp.single 2 (⟨r.val, lt_trans r.isLt hkm⟩ : Fin m) (1 : ℝ)
    have hA_range : LinearMap.range (Matrix.toEuclideanLin A) ≤
        Submodule.span ℝ (Set.range eA) := by
      rintro y ⟨x, rfl⟩
      have hdecomp : Matrix.toEuclideanLin A x =
          ∑ r : Fin k, (x.ofLp ⟨r.val, lt_trans r.isLt hkn⟩) • eA r := by
        ext i
        change (A.mulVec x.ofLp) i =
          (∑ r : Fin k, (x.ofLp ⟨r.val, lt_trans r.isLt hkn⟩) • eA r).ofLp i
        rw [WithLp.ofLp_sum]
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, eA, PiLp.single_apply]
        by_cases hik : i.val < k
        · have hin : i.val < n := lt_trans hik hkn
          rw [Finset.sum_eq_single (⟨i.val, hin⟩ : Fin n)]
          · rw [Finset.sum_eq_single (⟨i.val, hik⟩ : Fin k)]
            · simp [hik]
            · intro r _ hr
              have hne : i ≠ (⟨r.val, lt_trans r.isLt hkm⟩ : Fin m) := by
                intro heq
                apply hr
                exact Fin.ext (congrArg (fun z : Fin m => z.val) heq).symm
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro j _ hj
            have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
          · intro r _
            have hne : i ≠ (⟨r.val, lt_trans r.isLt hkm⟩ : Fin m) := by
              intro heq
              exact hik (congrArg (fun z : Fin m => z.val) heq ▸ r.isLt)
            simp [hne]
          · intro j _
            simp [hik]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hA_finrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ k := by
      calc Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A))
          ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range eA)) :=
            Submodule.finrank_mono hA_range
        _ ≤ (Set.range eA).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Fin k) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = k := Fintype.card_fin k
    have hA_zero : tailNorm k A = 0 := tailNorm_eq_zero_of_finrank_range_le A hA_finrank
    let eB : EuclideanSpace ℝ (Fin m) := PiLp.single 2 (⟨k, hkm⟩ : Fin m) (1 : ℝ)
    have hB_range : LinearMap.range (Matrix.toEuclideanLin B) ≤
        Submodule.span ℝ ({eB} : Set (EuclideanSpace ℝ (Fin m))) := by
      rintro y ⟨x, rfl⟩
      have hdecomp : Matrix.toEuclideanLin B x = (x.ofLp ⟨k, hkn⟩) • eB := by
        ext i
        change (B.mulVec x.ofLp) i = ((x.ofLp ⟨k, hkn⟩) • eB).ofLp i
        rw [WithLp.ofLp_smul]
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, eB, PiLp.single_apply]
        by_cases hik : i.val = k
        · rw [Finset.sum_eq_single (⟨k, hkn⟩ : Fin n)]
          · have hi_eq : i = (⟨k, hkm⟩ : Fin m) := Fin.ext hik
            simp [hi_eq]
          · intro j _ hj
            have hne : j.val ≠ k := fun heq => hj (Fin.ext heq)
            simp [hik, Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero]
          · have hi_ne : i ≠ (⟨k, hkm⟩ : Fin m) := fun heq =>
              hik (congrArg (fun z : Fin m => z.val) heq)
            simp [hi_ne]
          · intro j _
            simp [hik]
      rw [hdecomp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hB_finrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B)) ≤ k := by
      calc Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B))
          ≤ Module.finrank ℝ (Submodule.span ℝ ({eB} : Set (EuclideanSpace ℝ (Fin m)))) :=
            Submodule.finrank_mono hB_range
        _ ≤ ({eB} : Set (EuclideanSpace ℝ (Fin m))).toFinset.card := finrank_span_le_card _
        _ = 1 := by simp
        _ ≤ k := hk
    have hB_zero : tailNorm k B = 0 := tailNorm_eq_zero_of_finrank_range_le B hB_finrank
    let C : Matrix (Fin m) (Fin n) ℝ := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
    let eC : Fin (k + 1) → EuclideanSpace ℝ (Fin m) :=
      fun r => PiLp.single 2 (⟨r.val, lt_of_lt_of_le r.isLt hkm⟩ : Fin m) (1 : ℝ)
    have hC_sub : Submodule.span ℝ (Set.range eC) ≤
        LinearMap.range (Matrix.toEuclideanLin C) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine ⟨(2 : ℝ) • PiLp.single 2 (⟨r.val, lt_of_lt_of_le r.isLt hkn⟩ : Fin n) (1 : ℝ), ?_⟩
      rw [map_smul]
      ext i
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, toEuclideanLin_single]
      simp only [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A, B, Matrix.of_apply,
        eC, PiLp.single_apply]
      by_cases hi : i = (⟨r.val, lt_of_lt_of_le r.isLt hkm⟩ : Fin m)
      · subst hi
        have hr_le : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
        rcases lt_or_eq_of_le hr_le with hlt_r | heq_r
        · have hne : r.val ≠ k := ne_of_lt hlt_r
          simp [hlt_r, hne]
        · simp [heq_r]
      · have hne : i.val ≠ r.val := fun heq => hi (Fin.ext heq)
        simp [hi, hne]
    have hC_linind : LinearIndependent ℝ eC := by
      rw [Fintype.linearIndependent_iff]
      intro g hg r
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin m) =>
        v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩) hg
      rw [WithLp.ofLp_sum, WithLp.ofLp_zero] at hval
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        eC, PiLp.single_apply] at hval
      rw [Finset.sum_eq_single r] at hval
      · simpa using hval
      · intro s _ hs
        have hne : (⟨r.val, lt_of_lt_of_le r.isLt hkm⟩ : Fin m) ≠
            ⟨s.val, lt_of_lt_of_le s.isLt hkm⟩ := fun heq =>
          hs (Fin.ext (congrArg (fun z : Fin m => z.val) heq).symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hC_finrank : k + 1 ≤ Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin C)) := by
      calc k + 1 = Fintype.card (Fin (k + 1)) := (Fintype.card_fin _).symm
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range eC)) :=
            (finrank_span_eq_card hC_linind).symm
        _ ≤ Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin C)) :=
            Submodule.finrank_mono hC_sub
    have hsv_pos : 0 < (Matrix.toEuclideanLin C).singularValues k :=
      (LinearMap.singularValues_pos_iff_lt_finrank_range _).mpr (Nat.lt_of_succ_le hC_finrank)
    have hC_pos : 0 < tailNorm k C := by
      unfold tailNorm
      apply Real.sqrt_pos.mpr
      have hk_mem : k ∈ Finset.Ico k m := Finset.mem_Ico.mpr ⟨le_rfl, hkm⟩
      have hterm_pos : 0 < ((Matrix.toEuclideanLin C).singularValues k) ^ 2 := sq_pos_of_pos hsv_pos
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun i _ => sq_nonneg _) hk_mem)
    have hineq := hconv.2 (Set.mem_univ A) (Set.mem_univ B)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hA_zero, hB_zero, mul_zero, add_zero] at hineq
    linarith
  · intro hmin
    have hfun : tailNorm (m := m) (n := n) k = fun _ => (0 : ℝ) := by
      ext A
      exact tailNorm_eq_zero_of_finrank_range_le A ((finrank_range_toEuclideanLin_le_min A).trans hmin)
    rw [hfun]
    exact convexOn_const 0 convex_univ
