import OMAStatements.S_mo_187636

open Matrix

private theorem dot_self_sq {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v = ∑ i, (v i)^2 := by simp [dotProduct, sq]

theorem OMA.solution : type_of% @OMA.S_mo_187636.main := by
  intro p n C _
  let K := ∑ i, ∑ j, (C i j)^2
  let t := (Real.sqrt (1+K))⁻¹
  let E := (t • (1 : Matrix (Fin p) (Fin p) ℝ)) * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpos : 0 < 1+K := by linarith
  have bound (v : Fin n → ℝ) : (C *ᵥ v) ⬝ᵥ (C *ᵥ v) ≤ K * (v ⬝ᵥ v) := by
    rw [dot_self_sq, dot_self_sq, show K = ∑ i, ∑ j, (C i j)^2 from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) v
  change (0 < t ∧ (1 - E.transpose * E).PosSemidef) ∧ _
  constructor
  · refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hpos), ?_⟩
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · rw [Matrix.isHermitian_iff_isSymm]
      change (1 - E.transpose * E).transpose = _
      simp [Matrix.transpose_mul]
    · intro v
      rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hE : E = t • C := by simp [E, Matrix.smul_mul]
      rw [hE, Matrix.smul_mulVec, dot_self_sq, dot_self_sq]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      have ht : t ^ 2 = (1+K)⁻¹ := by simp [t, inv_pow, Real.sq_sqrt hpos.le]
      rw [ht, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hpos]
      have hb := bound v
      rw [dot_self_sq, dot_self_sq] at hb
      nlinarith [show 0 ≤ ∑ i, (v i)^2 by positivity]
  · intro u v e he
    change 2 * (u ⬝ᵥ (C *ᵥ v)) ≤ e * (u ⬝ᵥ u) + (K/e) * (v ⬝ᵥ v)
    let z := C *ᵥ v
    have h (i : Fin p) : 2 * (u i * z i) ≤ e * (u i)^2 + (z i)^2/e := by
      rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ he]
      nlinarith [sq_nonneg (e * u i - z i)]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hs
    have hz : z ⬝ᵥ z / e ≤ (K * (v ⬝ᵥ v)) / e := div_le_div_of_nonneg_right (bound v) he.le
    rw [dot_self_sq z] at hz
    calc
      _ ≤ e * (u ⬝ᵥ u) + (∑ i, (z i)^2) / e := by
        rw [dot_self_sq u]
        exact hs
      _ ≤ e * (u ⬝ᵥ u) + (K * (v ⬝ᵥ v)) / e := by linarith
      _ = _ := by ring
