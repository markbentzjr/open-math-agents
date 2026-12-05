import OMAStatements.S_mo_348019
import Mathlib

open Set OMA.S_mo_348019
open scoped InnerProductSpace

private lemma extend_gram_permutation {d m : ℕ} (v : Fin m → Space d) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i j, ⟪v (σ i), v (σ j)⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ∃ T : Space d ≃ₗᵢ[ℝ] Space d, ∀ i, T (v i) = v (σ i) := by
  let A := Fintype.linearCombination ℝ v
  let B := Fintype.linearCombination ℝ (fun i => v (σ i))
  have hnorm (a : Fin m → ℝ) : ‖B a‖ = ‖A a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hσ]
  have hk : A.ker ≤ B.ker := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    exact norm_eq_zero.mp (by rw [hnorm, ha, norm_zero])
  let L : A.range →ₗ[ℝ] Space d :=
    (A.ker.liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (a : Fin m → ℝ) : L (A.rangeRestrict a) = B a := by
    change A.ker.liftQ B hk (A.quotKerEquivRange.symm ⟨A a, _⟩) = B a
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let I : A.range →ₗᵢ[ℝ] Space d :=
    { toLinearMap := L
      norm_map' := by
        rintro ⟨y, ⟨a, rfl⟩⟩
        change ‖L (A.rangeRestrict a)‖ = ‖A a‖
        rw [hL, hnorm] }
  let T := LinearIsometryEquiv.ofSurjective I.extend
    (LinearMap.surjective_of_injective (f := I.extend.toLinearMap) I.extend.injective)
  refine ⟨T, fun i => ?_⟩
  let a : Fin m → ℝ := Pi.single i 1
  have hA : A a = v i := by simp [A, a]
  have hB : B a = v (σ i) := by simp [B, a]
  exact calc
    T (v i) = I.extend (A a) := by rw [hA]; rfl
    _ = I (A.rangeRestrict a) := I.extend_apply (A.rangeRestrict a)
    _ = B a := hL a
    _ = v (σ i) := hB

theorem OMA.solution : type_of% @OMA.S_mo_348019.main := by
  classical
  intro d m v hv
  refine ⟨?_, ?_, ?_⟩
  · intro T
    constructor
    · intro hT
      have he (i : Fin m) : ∃ j, v j = T (v i) := by
        apply Set.mem_range.mp
        rw [← hT]
        exact ⟨v i, mem_range_self i, rfl⟩
      choose f hf using he
      have fi : Function.Injective f := by
        intro i j h
        exact hv (T.injective ((hf i).symm.trans ((congrArg v h).trans (hf j))))
      refine ⟨Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩, fun i => (hf i).symm⟩
    · rintro ⟨σ, hσ⟩
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨σ i, (hσ i).symm⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨i, rfl⟩ := σ.surjective j
        exact ⟨v i, mem_range_self i, hσ i⟩
  · intro σ
    constructor
    · exact extend_gram_permutation v σ
    · rintro ⟨T, hT⟩ i j
      rw [← hT, ← hT]
      exact T.inner_map_map _ _
  · intro T U h x hx
    let D : Space d →ₗ[ℝ] Space d := T.toLinearEquiv.toLinearMap - U.toLinearEquiv.toLinearMap
    have hs : Submodule.span ℝ (range v) ≤ D.ker := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i)))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hx))
