import FormalConjectures.Wikipedia.WallSunSun

/-! # The discriminant of a squarefree quadratic field when d is one modulo four -/
-- Original proof: @steveDOTdigital. Trace and basis simplifications: @Ciphore.

namespace OMA.Q
open QuadraticAlgebra NumberField Polynomial
variable {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]
abbrev K (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0
def be (d : ℤ) : K d := ⟨1/2,1/2⟩
theorem tr (x : K d) : Algebra.trace ℚ (K d) x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis _ _), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis]
  ring
theorem ib (hd : d ≡ 1 [ZMOD 4]) : IsIntegral ℤ (be d) := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hd
  refine ⟨X^2 - X + C t, by monicity!, ?_⟩
  change aeval (be d) (X ^ 2 - X + C t) = 0
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C]
  have htQ : (1 : ℚ) - d = 4 * t := by exact_mod_cast ht
  ext <;> norm_num [be, pow_two] <;> linarith [htQ]
theorem db : Algebra.discr ℚ ![(1 : K d), be d] = (d : ℚ) := by
  simp [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply, Algebra.traceForm_apply, tr, be]
  ring
theorem fd (hd : d ≡ 1 [ZMOD 4]) : NumberField.discr (K d) = d := by
  let e := (integralBasis (K d)).indexEquiv (QuadraticAlgebra.basis (d : ℚ) 0)
  let b := (integralBasis (K d)).reindex e
  let v : Fin 2 → K d := ![1, be d]
  let M := b.toMatrix v
  have hi (i j : Fin 2) : IsIntegral ℤ (M i j) := by
    let a : 𝓞 (K d) := ⟨v j, by fin_cases j; exacts [isIntegral_one, ib hd]⟩
    change IsIntegral ℤ (b.repr (algebraMap (𝓞 (K d)) (K d) a) i)
    rw [Module.Basis.repr_reindex_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hi)
  have h := Algebra.discr_of_matrix_vecMul b M
  rw [b.toMatrix_map_vecMul v, db, ← hn] at h
  simp only [b, Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr] at h
  change (d : ℚ) = (n : ℚ)^2 * (NumberField.discr (K d) : ℚ) at h
  have h' : d = n^2 * NumberField.discr (K d) := by exact_mod_cast h
  have hu : IsUnit n := (Fact.out : Squarefree d) n ⟨_, by simpa [pow_two] using h'⟩
  simpa [pow_two, Int.isUnit_mul_self hu] using h'.symm
end OMA.Q

theorem OMA.solution : type_of% @QuadraticAlgebra.discr_rat_of_modEq_one := by
  exact OMA.Q.fd
