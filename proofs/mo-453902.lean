import OMAStatements.S_mo_453902

open OMA.S_mo_453902

theorem unitaryProductEstimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Set ℂ) (hunit : ∀ z ∈ P, ‖z‖ = 1) (hmul : ∀ z ∈ P, ∀ w ∈ P, z*w ∈ P) :
    locallyUniformMul H P := by
  refine ⟨1,zero_lt_one,?_⟩
  intro ε hε
  refine ⟨ε/2,by positivity,?_⟩
  intro a a' b b' _ _ _ _ ha hb
  obtain ⟨z,hz,ha⟩ := ha
  obtain ⟨w,hw,hb⟩ := hb
  refine ⟨z*w,hmul z hz w hw,?_⟩
  let op (u : H ≃ₗᵢ[ℂ] H) := u.toLinearIsometry.toContinuousLinearMap
  let C := z • op a'
  let D := w • op b'
  have hC : ‖C‖ ≤ 1 := by
    dsimp only [C]
    rw [norm_smul,hunit _ hz,one_mul]
    exact a'.toLinearIsometry.norm_toContinuousLinearMap_le
  have hB : ‖op b‖ ≤ 1 := b.toLinearIsometry.norm_toContinuousLinearMap_le
  change ‖op a*op b - (z*w) • (op a'*op b')‖ < ε
  have he : (z*w) • (op a'*op b') = C*D := by
    simp only [C,D,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm z w]
  rw [he,show op a*op b-C*D = (op a-C)*op b + C*(op b-D) by noncomm_ring]
  calc
    _ ≤ ‖(op a-C)*op b‖ + ‖C*(op b-D)‖ := norm_add_le _ _
    _ ≤ ‖op a-C‖ * ‖op b‖ + ‖C‖ * ‖op b-D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖op a-C‖ * 1 + 1 * ‖op b-D‖ := by gcongr
    _ < ε := by
      change ‖op a-C‖ < ε/2 at ha
      change ‖op b-D‖ < ε/2 at hb
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_453902.main := by
  intro H _ _ _
  constructor
  · apply unitaryProductEstimate
    · simp
    · simp
  · apply unitaryProductEstimate
    · exact fun _ h => h
    · intro z hz w hw
      change ‖z*w‖ = 1
      rw [norm_mul,show ‖z‖ = 1 from hz,show ‖w‖ = 1 from hw,one_mul]
