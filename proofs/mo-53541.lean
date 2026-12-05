import OMAStatements.S_mo_53541

open OMA.S_mo_53541

theorem OMA.solution : type_of% @OMA.S_mo_53541.main := by
  classical
  constructor
  · intro g
    have hn : (sampleSize g : ℝ) ≠ 0 := by
      fin_cases g <;> norm_num [sampleSize]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, weight]
    field_simp
  intro p x y
  let w (i : Obs) := Real.sqrt (weight i.1)
  have hw (i : Obs) : w i ^ 2 = weight i.1 := by
    apply Real.sq_sqrt
    obtain ⟨g, j⟩ := i
    fin_cases g <;> norm_num [weight, share, sampleSize]
  let v : EuclideanSpace ℝ Obs := WithLp.toLp 2 (fun i => w i * y i)
  let A : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Obs :=
    { toFun := fun b => WithLp.toLp 2 (fun i => w i * x i b)
      map_add' := by intro b c; ext i; simp [mul_add]
      map_smul' := by intro r b; ext i; simp [mul_left_comm] }
  have hcost (b : Fin p → ℝ) : ‖v - A b‖ ^ 2 = loss x y b := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (w i * y i - w i * x i b) ^ 2 = weight i.1 * (y i - x i b) ^ 2
    rw [← mul_sub, mul_pow, hw]
  let U := LinearMap.range A
  obtain ⟨b, hb⟩ := U.starProjection_apply_mem v
  refine ⟨b, fun c => ?_⟩
  rw [← hcost, ← hcost]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [hb, Submodule.starProjection_minimal]
  let z : U := ⟨A c, ⟨c, rfl⟩⟩
  exact ciInf_le (f := fun u : U => ‖v - (u : EuclideanSpace ℝ Obs)‖)
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ z
