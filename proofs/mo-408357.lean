import OMAStatements.S_mo_408357

-- Problem: mo-408357
-- Credit: @Aryan-Poonacha

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_408357.main := by
  intro H _ _ _ P Q hP hQ
  obtain ⟨hA, hPA⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  have hPx : ∀ y, P y = (P.range).starProjection y := fun y => DFunLike.congr_fun hPA y
  have hPmem : ∀ y, P y ∈ P.range := fun y => ⟨y, rfl⟩
  have hPorth : ∀ y, y - P y ∈ (P.range)ᗮ := fun y => by
    rw [hPx]; exact sub_starProjection_mem_orthogonal y
  have hPP : ∀ y, P (P y) = P y := fun y => by
    have := hP.1; exact DFunLike.congr_fun this y
  ext x
  simp only [OMA.S_mo_408357.join, OMA.S_mo_408357.rangeProj, add_apply]
  set K := (P.range ⊔ Q.range).topologicalClosure with hK
  set N := (((1 - P) * Q).range).topologicalClosure with hN
  have hT : ∀ y, ((1 - P) * Q) y = Q y - P (Q y) := fun y => by simp
  have hNA : N ≤ (P.range)ᗮ := by
    apply topologicalClosure_minimal _ _ (isClosed_orthogonal _)
    rintro _ ⟨z, rfl⟩
    rw [ContinuousLinearMap.coe_coe, hT]; exact hPorth _
  have hNK : N ≤ K := by
    apply topologicalClosure_mono
    rintro _ ⟨z, rfl⟩
    rw [ContinuousLinearMap.coe_coe, hT]
    exact sub_mem (mem_sup_right ⟨z, rfl⟩) (mem_sup_left ⟨Q z, rfl⟩)
  have hKN : ∀ w ∈ K, w - P w ∈ N := by
    intro w hw
    have hw' : w ∈ closure ((P.range ⊔ Q.range : Submodule ℂ H) : Set H) := by
      rw [← topologicalClosure_coe]; exact hw
    have hc : Continuous fun y : H => y - P y := continuous_id.sub P.continuous
    have := map_mem_closure hc hw' (t := (((1 - P) * Q).range : Set H)) (by
      intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hy
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      refine ⟨b', ?_⟩
      simp only [ContinuousLinearMap.coe_coe, hT, map_add, hPP]
      abel)
    rw [← topologicalClosure_coe] at this
    exact this
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact K.add_mem (le_topologicalClosure _ (mem_sup_left (hPmem x)))
      (hNK (starProjection_apply_mem N x))
  · intro w hw
    have e1 : inner ℂ (x - P x) (P w) = 0 :=
      inner_left_of_mem_orthogonal (hPmem w) (hPorth x)
    have e2 : inner ℂ (N.starProjection x) (P w) = 0 :=
      inner_left_of_mem_orthogonal (hPmem w) (hNA (starProjection_apply_mem N x))
    have e3 : inner ℂ (x - N.starProjection x) (w - P w) = 0 :=
      inner_left_of_mem_orthogonal (hKN w hw) (sub_starProjection_mem_orthogonal x)
    have e4 : inner ℂ (P x) (w - P w) = 0 :=
      inner_right_of_mem_orthogonal (hPmem x) (hPorth w)
    have hw2 : w = P w + (w - P w) := by abel
    rw [hw2, inner_add_right]
    simp only [inner_sub_left, inner_add_left] at e1 e3 ⊢
    linear_combination e1 - e2 + e3 - e4
